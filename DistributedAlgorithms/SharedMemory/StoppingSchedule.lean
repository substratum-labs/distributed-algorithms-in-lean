import DistributedAlgorithms.SharedMemory.StoppingRMWAgreement
import DistributedAlgorithms.IOA.ExecutionBlocks
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Realizing input-first schedules as fair stopping executions
(Lynch, *Distributed Algorithms*, §§12.2.1–12.2.4). -/
namespace DistributedAlgorithms.SharedMemory.StoppingSchedule

open IOA
open StoppingRMWAgreement (Action algorithmRole owner)

variable {n : Nat} {C V : Type}

/-- The state effects needed to realize a schedule, with the control label
determined by the process action. The read/write model supplies these functions. -/
structure Machine (n : Nat) (C : Type) (V : Type := Bool) where
  initial : (Fin n → V) → C
  receive : C → Fin n → V → C
  advance : C → Fin n → C
  output : C → Fin n → Option V
  receive_initial : ∀ u i b, receive (initial u) i b = initial (Function.update u i b)

structure State (n : Nat) (C : Type) where
  data : C
  inited : Set (Fin n)
  stopped : Set (Fin n)

namespace Machine

variable (M : Machine n C V) [Inhabited V]

def action (s : C) (i : Fin n) : Action n V :=
  match M.output s i with
  | none => .access i
  | some b => .decide i b

omit [Inhabited V] in
@[simp] theorem owner_action (s : C) (i : Fin n) :
    owner (M.action s i) = some i := by
  unfold action
  split <;> rfl

omit [Inhabited V] in
@[simp] theorem action_eq_decide (s : C) (i j : Fin n) (b : V) :
    M.action s i = .decide j b ↔ i = j ∧ M.output s i = some b := by
  unfold action
  split <;> simp_all

def start : State n C := ⟨M.initial (fun _ => default), ∅, ∅⟩

def halt (s : State n C) (i : Fin n) : State n C :=
  {s with stopped := insert i s.stopped}

noncomputable def input (s : State n C) (i : Fin n) (b : V) : State n C :=
  open Classical in
  if i ∈ s.stopped then s
  else {s with data := M.receive s.data i b, inited := insert i s.inited}

def next (s : State n C) (i : Fin n) : State n C :=
  {s with data := M.advance s.data i}

inductive Step : State n C → Action n V → State n C → Prop
  | init (s) (i) (b) : Step s (.init i b) (M.input s i b)
  | stop (s) (i) : Step s (.stop i) (halt s i)
  | run (s) (i) : i ∈ s.inited → i ∉ s.stopped → Step s (M.action s.data i) (M.next s i)

noncomputable def system : Automaton (State n C) (Action n V) where
  role := algorithmRole
  initial s := s = M.start
  step := M.Step
  initialized := ⟨M.start, rfl⟩
  step_labeled := by intro s a t _; cases a <;> simp [algorithmRole]
  input_enabled := by
    intro s a h
    cases a with
    | init i b => exact ⟨M.input s i b, .init s i b⟩
    | stop i => exact ⟨halt s i, .stop s i⟩
    | access _ => cases h
    | decide _ _ => cases h

noncomputable def tasks : TaskPartition M.system where
  Task := Fin n
  member i a := owner a = some i
  nonempty i := ⟨.access i, rfl⟩
  covers a := by cases a <;> simp [LocallyControlled, system, algorithmRole, owner]
  disjoint h g := Option.some.inj (h.symm.trans g)

theorem disabled_of_stopped {i : Fin n} {s : State n C} (hi : i ∈ s.stopped) :
    ¬ M.tasks.Enabled i s := by
  rintro ⟨a, t, ha, step⟩
  change owner a = some i at ha
  change M.Step s a t at step
  cases step with
  | init => cases ha
  | stop => cases ha
  | run j _ live =>
    rw [M.owner_action] at ha
    obtain rfl := Option.some.inj ha
    exact live hi

theorem disabled_of_not_inited {i : Fin n} {s : State n C} (hi : i ∉ s.inited) :
    ¬ M.tasks.Enabled i s := by
  rintro ⟨a, t, ha, step⟩
  change owner a = some i at ha
  change M.Step s a t at step
  cases step with
  | init => cases ha
  | stop => cases ha
  | run j hinit _ =>
    rw [M.owner_action] at ha
    obtain rfl := Option.some.inj ha
    exact hi hinit

theorem enabled_of_inited_not_stopped {i : Fin n} {s : State n C}
    (hinit : i ∈ s.inited) (hlive : i ∉ s.stopped) :
    M.tasks.Enabled i s :=
  ⟨M.action s.data i, M.next s i, M.owner_action s.data i, .run s i hinit hlive⟩

omit [Inhabited V] in
theorem inited_mono_step {s t : State n C} {a : Action n V}
    (step : M.Step s a t) {j : Fin n} (hj : j ∈ s.inited) : j ∈ t.inited := by
  cases step with
  | init i b =>
    unfold input
    split
    · exact hj
    · exact Or.inr hj
  | stop => exact hj
  | run => exact hj

theorem inited_mono {r : Path (State n C) (Action n V)} (legal : r.Legal M.system)
    {k m : Nat} (hle : k ≤ m) {i : Fin n} (hi : i ∈ (r.stateAt k).inited) :
    i ∈ (r.stateAt m).inited := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => simpa using hi
  | succ d ih =>
    rw [← Nat.add_assoc]
    cases he : r.events.get? (k + d) with
    | none =>
      simpa [Path.stateAt, he] using ih
    | some p =>
      rcases p with ⟨a, t⟩
      have hs : r.stateAt (k + d + 1) = t := by simp [Path.stateAt, he]
      rw [hs]
      exact M.inited_mono_step (legal (k + d) a t he) ih

noncomputable def visibleLetter (e : Action n V × State n C) : Option (Action n V) :=
  Option.guard (external M.system) e.1

noncomputable def visibleCount (r : Path (State n C) (Action n V)) (k : Nat) : Nat :=
  r.events.count M.visibleLetter k

theorem observable_get?_iff {r : Path (State n C) (Action n V)} {a : Action n V}
    (hv : external M.system a = true) (k : Nat) :
    (r.observable M.system).get? k = some a ↔
      ∃ j, M.visibleCount r j = k ∧ ∃ t, r.events.get? j = some (a, t) := by
  have h : r.observable M.system = r.events.filterMap M.visibleLetter := by
    unfold Path.observable Path.actions Word.filter
    rw [Word.filterMap_filterMap]
    rfl
  rw [h, Word.filterMap_get?_iff]
  constructor
  · rintro ⟨j, rank, hit⟩
    obtain ⟨⟨b, t⟩, he, keep⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨rfl, _⟩ := Option.guard_eq_some_iff.mp keep
    exact ⟨j, rank, t, he⟩
  · rintro ⟨j, rank, t, he⟩
    exact ⟨j, rank, by simp [he, visibleLetter, Option.guard, hv]⟩

theorem visibleCount_lt {r : Path (State n C) (Action n V)} {a : Action n V}
    (hv : external M.system a = true) {j k : Nat} {t : State n C}
    (he : r.events.get? j = some (a, t)) (hlt : j < k) :
    M.visibleCount r j < M.visibleCount r k := by
  have le : M.visibleCount r (j + 1) ≤ M.visibleCount r k := Word.rank_mono _ hlt
  change M.visibleCount r j + 1 ≤ M.visibleCount r k
  simpa [visibleCount, Word.count_succ, he, visibleLetter, Option.guard, hv] using le

theorem visibleCount_inj {r : Path (State n C) (Action n V)} {a b : Action n V}
    (ha : external M.system a = true) (hb : external M.system b = true)
    {j k : Nat} {t u : State n C}
    (hj : r.events.get? j = some (a, t)) (hk : r.events.get? k = some (b, u))
    (heq : M.visibleCount r j = M.visibleCount r k) :
    j = k := by
  rcases Nat.lt_trichotomy j k with hlt | rfl | hgt
  · exact absurd heq (Nat.ne_of_lt (M.visibleCount_lt ha hj hlt))
  · rfl
  · exact absurd heq.symm (Nat.ne_of_lt (M.visibleCount_lt hb hk hgt))

theorem init_unique_of_userWellFormed {r : Path (State n C) (Action n V)}
    (hw : StoppingRMWAgreement.UserWellFormed (r.observable M.system))
    {j k : Nat} {i : Fin n} {u v : V} {t t' : State n C}
    (hj : r.events.get? j = some (.init i u, t))
    (hk : r.events.get? k = some (.init i v, t')) :
    j = k := by
  have hj' := (M.observable_get?_iff (r := r) (a := .init i u) rfl (M.visibleCount r j)).2
    ⟨j, rfl, t, hj⟩
  have hk' := (M.observable_get?_iff (r := r) (a := .init i v) rfl (M.visibleCount r k)).2
    ⟨k, rfl, t', hk⟩
  exact M.visibleCount_inj (a := .init i u) (b := .init i v) rfl rfl hj hk (hw hj' hk')

def config (u : Fin n → V) (σ : Nat → Fin n) : Nat → C
  | 0 => M.initial u
  | k + 1 => M.advance (config u σ k) (σ k)

abbrev Cofinal (σ : Nat → Fin n) (i : Fin n) := UnboundedlyOften (fun k => σ k = i)

/-- A cutoff never suppresses a step. Different ports stop at different slots. -/
structure Cuts (σ : Nat → Fin n) where
  cutoff : Fin n → Option Nat
  after_last : ∀ {i k t}, cutoff i = some t → σ k = i → k < t
  distinct : ∀ {i j t}, cutoff i = some t → cutoff j = some t → i = j
  never : ∀ i, cutoff i = none ↔ Cofinal σ i

theorem exists_bound (σ : Nat → Fin n) :
    ∃ B : Nat, ∀ i, ¬ Cofinal σ i → ∀ k, σ k = i → k < B := by
  classical
  have hb (i : Fin n) : ∃ b : Nat, ¬ Cofinal σ i → ∀ k, σ k = i → k < b := by
    by_cases h : Cofinal σ i
    · exact ⟨0, fun h' => False.elim (h' h)⟩
    · unfold Cofinal UnboundedlyOften at h
      push Not at h
      obtain ⟨b, hb⟩ := h
      exact ⟨b, fun _ k eq => Nat.lt_of_not_ge fun hl => hb k hl eq⟩
  choose b hb using hb
  refine ⟨∑ i, b i, ?_⟩
  intro i hc k eq
  exact (hb i hc k eq).trans_le
    (Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

/-- Pick a single bound past all last non-cofinal steps and allocate
one slot per port after that bound. -/
noncomputable def finiteCuts (σ : Nat → Fin n) : Cuts σ := by
  classical
  let B := (exists_bound σ).choose
  have hB := (exists_bound σ).choose_spec
  let cut (i : Fin n) := if Cofinal σ i then none else some (B + i.val)
  refine ⟨cut, ?_, ?_, ?_⟩
  · intro i k t hh he
    dsimp [cut] at hh
    split at hh
    · contradiction
    · rename_i h
      have hl : k < B := hB i h k he
      have ht := Option.some.inj hh
      omega
  · intro i j t hi hj
    dsimp [cut] at hi hj
    split at hi
    · contradiction
    split at hj
    · contradiction
    apply Fin.ext
    have hi' := Option.some.inj hi
    have hj' := Option.some.inj hj
    omega
  · intro i
    simp [cut]

namespace Cuts

variable {σ : Nat → Fin n} (cuts : Cuts σ)

def stopped (k : Nat) : Set (Fin n) :=
  {i | ∃ t < k, cuts.cutoff i = some t}

theorem actor_live (k : Nat) : σ k ∉ cuts.stopped (k + 1) := by
  rintro ⟨t, ht, he⟩
  have := cuts.after_last he rfl
  omega

noncomputable def atSlot (k : Nat) : Option (Fin n) :=
  open Classical in
  if h : ∃ i, cuts.cutoff i = some k then some h.choose else none

theorem atSlot_eq_some (k : Nat) (i : Fin n) :
    cuts.atSlot k = some i ↔ cuts.cutoff i = some k := by
  classical
  unfold atSlot
  split
  · rename_i h
    simp only [Option.some.injEq]
    constructor
    · intro e
      rw [← e]
      exact h.choose_spec
    · exact cuts.distinct h.choose_spec
  · rename_i h
    exact ⟨by simp, fun he => False.elim (h ⟨i, he⟩)⟩

theorem stopped_succ_none {k : Nat} (h : cuts.atSlot k = none) :
    cuts.stopped (k + 1) = cuts.stopped k := by
  ext i
  constructor
  · rintro ⟨t, ht, he⟩
    refine ⟨t, ?_, he⟩
    by_contra hn
    have : t = k := by omega
    subst t
    have hs := (cuts.atSlot_eq_some k i).2 he
    rw [h] at hs
    contradiction
  · rintro ⟨t, ht, he⟩
    exact ⟨t, by omega, he⟩

theorem stopped_succ_some {k : Nat} {i : Fin n} (h : cuts.atSlot k = some i) :
    cuts.stopped (k + 1) = insert i (cuts.stopped k) := by
  ext j
  change (∃ t < k + 1, cuts.cutoff j = some t) ↔ j = i ∨ ∃ t < k, cuts.cutoff j = some t
  have hi := (cuts.atSlot_eq_some k i).1 h
  constructor
  · rintro ⟨t, ht, he⟩
    by_cases hk : t = k
    · subst t
      exact Or.inl (cuts.distinct he hi)
    · exact Or.inr ⟨t, by omega, he⟩
  · rintro (rfl | ⟨t, ht, he⟩)
    · exact ⟨k, by omega, hi⟩
    · exact ⟨t, by omega, he⟩

end Cuts

private theorem legal_singleton {S A : Type} {sys : Automaton S A}
    {s t : S} {a : A} (h : sys.step s a t) :
    (Path.ofList s [(a, t)]).Legal sys := by
  intro k b u he
  cases k with
  | zero =>
    change some (a, t) = some (b, u) at he
    cases he
    exact h
  | succ k =>
    change ([(a, t)] : List (A × S))[k + 1]? = some (b, u) at he
    simp at he

private theorem legal_pair {S A : Type} {sys : Automaton S A}
    {s t u : S} {a b : A} (h : sys.step s a t) (g : sys.step t b u) :
    (Path.ofList s [(a, t), (b, u)]).Legal sys := by
  intro k c v he
  rcases k with _ | (_ | k)
  · change some (a, t) = some (c, v) at he
    cases he
    exact h
  · change some (b, u) = some (c, v) at he
    cases he
    exact g
  · change ([(a, t), (b, u)] : List (A × S))[k + 2]? = some (c, v) at he
    simp at he

private def initAt (u : Fin n → V) (k : Nat) (i : Fin n) : V :=
  if i.val < k then u i else default

private theorem initAt_succ (u : Fin n → V) (k : Fin n) :
    Function.update (initAt u k.val) k (u k) = initAt u (k.val + 1) := by
  funext i
  by_cases hi : i = k
  · subst i
    simp [initAt]
  · have hne : i.val ≠ k.val := fun h => hi (Fin.ext h)
    have hlt : i.val < k.val + 1 ↔ i.val < k.val := by omega
    simp [Function.update_of_ne hi, initAt, hlt]

private def initedAt (k : Nat) : Set (Fin n) :=
  {i | i.val < k}

private theorem initedAt_zero : (initedAt 0 : Set (Fin n)) = ∅ := by
  ext i
  simp [initedAt]

private theorem initedAt_full : (initedAt n : Set (Fin n)) = Set.univ := by
  ext i
  simp [initedAt]

private theorem initedAt_succ (k : Fin n) :
    insert k (initedAt k.val) = initedAt (k.val + 1) := by
  ext i
  change i = k ∨ i.val < k.val ↔ i.val < k.val + 1
  constructor
  · rintro (rfl | h)
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt h
  · intro h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with hlt | heq
    · exact Or.inr hlt
    · exact Or.inl (Fin.ext heq)

variable (u : Fin n → V) {σ : Nat → Fin n} (cuts : Cuts σ)

private def boundary (k : Nat) : State n C :=
  if k < n then ⟨M.initial (initAt u k), initedAt k, ∅⟩
  else ⟨M.config u σ (k - n), Set.univ, cuts.stopped (k - n)⟩

private theorem boundary_init (k : Nat) (h : k ≤ n) :
    M.boundary u cuts k = ⟨M.initial (initAt u k), initedAt k, ∅⟩ := by
  by_cases hh : k < n
  · simp [boundary, hh]
  · have hk : k = n := by omega
    subst k
    have hu : initAt u n = u := funext fun i => ite_eq_left i.isLt
    have hi : (initedAt n : Set (Fin n)) = Set.univ := initedAt_full
    have hs : cuts.stopped 0 = ∅ := by ext i; simp [Cuts.stopped]
    simp [boundary, config, hu, hi, hs]

private noncomputable def block (k : Nat) : List (Action n V × State n C) :=
  if h : k < n then [(.init ⟨k, h⟩ (u ⟨k, h⟩), M.boundary u cuts (k + 1))]
  else
    let r := k - n
    let a := M.action (M.config u σ r) (σ r)
    let t := M.boundary u cuts (k + 1)
    match cuts.atSlot r with
    | none => [(a, t)]
    | some i => [(.stop i, halt (M.boundary u cuts k) i), (a, t)]

private theorem block_nonempty (k : Nat) : M.block u cuts k ≠ [] := by
  unfold block
  split
  · simp
  · dsimp only
    split <;> simp

private theorem block_legal (k : Nat) :
    (Path.ofList (M.boundary u cuts k) (M.block u cuts k)).Legal M.system := by
  classical
  unfold block
  split
  · rename_i hk
    apply legal_singleton
    change M.Step _ _ _
    rw [M.boundary_init u cuts k (by omega), M.boundary_init u cuts (k + 1) (by omega)]
    have h : M.input ⟨M.initial (initAt u k), initedAt k, ∅⟩ ⟨k, hk⟩ (u ⟨k, hk⟩) =
        ⟨M.initial (initAt u (k + 1)), initedAt (k + 1), ∅⟩ := by
      simp only [input, Set.notMem_empty, ↓reduceIte, M.receive_initial]
      rw [initAt_succ u ⟨k, hk⟩, initedAt_succ ⟨k, hk⟩]
    rw [← h]
    exact .init _ _ _
  · rename_i hk
    let r := k - n
    have hr : k + 1 - n = r + 1 := by dsimp [r]; omega
    have hb₀ : M.boundary u cuts k = ⟨M.config u σ r, Set.univ, cuts.stopped r⟩ := ite_eq_right hk
    have hb₁ : M.boundary u cuts (k + 1) =
        ⟨M.advance (M.config u σ r) (σ r), Set.univ, cuts.stopped (r + 1)⟩ := by
      unfold boundary
      rw [ite_eq_right (by omega : ¬ k + 1 < n), hr]
      rfl
    dsimp only
    split
    · rename_i he
      have hs := cuts.stopped_succ_none he
      apply legal_singleton
      change M.Step _ _ _
      rw [hb₀, hb₁, hs]
      apply Step.run
      · exact Set.mem_univ _
      · rw [← hs]
        exact cuts.actor_live r
    · rename_i i he
      apply legal_pair
      · exact Step.stop _ _
      · change M.Step _ _ _
        rw [hb₀, hb₁, cuts.stopped_succ_some he]
        apply Step.run
        · exact Set.mem_univ _
        · change σ r ∉ insert i (cuts.stopped r)
          rw [← cuts.stopped_succ_some he]
          exact cuts.actor_live r

private theorem block_end (k : Nat) :
    (Path.ofList (M.boundary u cuts k) (M.block u cuts k)).stateAt
      (M.block u cuts k).length = M.boundary u cuts (k + 1) := by
  unfold block
  split
  · rfl
  · dsimp only
    split <;> rfl

/-- Realize the schedule by emitting its ordered inputs, then taking one
process step per round with a stop inserted in front at its given cutoff. -/
noncomputable def path : Path (State n C) (Action n V) :=
  Path.concatBlocks (M.boundary u cuts 0) (M.block u cuts) (M.block_nonempty u cuts)

theorem path_execution : (M.path u cuts).IsExecution M.system := by
  apply Path.concatBlocks_isExecution _ (M.block_nonempty u cuts)
    (M.block_legal u cuts) (M.block_end u cuts)
  change M.boundary u cuts 0 = M.start
  have h0 : initAt u 0 = fun _ => default := funext fun i => by simp [initAt]
  rw [M.boundary_init u cuts 0 (Nat.zero_le _), initedAt_zero, h0]
  rfl

private noncomputable abbrev offset (k : Nat) := Word.blockOffset (M.block u cuts) k

private theorem hit_block {k j : Nat} (hj : j < (M.block u cuts k).length) :
    (M.path u cuts).events.get? (M.offset u cuts k + j) = (M.block u cuts k)[j]? :=
  Path.concatBlocks_event _ (M.block_nonempty u cuts) k hj

private theorem offset_ge (k : Nat) : k ≤ M.offset u cuts k :=
  Word.le_blockOffset (M.block_nonempty u cuts) k

theorem event_init (i : Fin n) :
    ∃ t, (M.path u cuts).events.get? (M.offset u cuts i.val) = some (.init i (u i), t) := by
  have he : M.block u cuts i.val = [(.init i (u i), M.boundary u cuts (i.val + 1))] := by
    simp [block, i.isLt]
  refine ⟨M.boundary u cuts (i.val + 1), ?_⟩
  have h := M.hit_block u cuts (k := i.val) (j := 0) (by simp [he])
  simpa [he] using h

theorem event_action (r : Nat) :
    ∃ k ≥ r, ∃ t, (M.path u cuts).events.get? k =
      some (M.action (M.config u σ r) (σ r), t) := by
  let k := n + r
  have hn : ¬ k < n := by dsimp [k]; omega
  have hsub : k - n = r := Nat.add_sub_cancel_left _ _
  cases h : cuts.atSlot r with
  | none =>
    have hb : M.block u cuts k =
        [(M.action (M.config u σ r) (σ r), M.boundary u cuts (k + 1))] := by
      simp [block, hn, hsub, h]
    have he := M.hit_block u cuts (k := k) (j := 0) (by simp [hb])
    exact ⟨M.offset u cuts k, (show r ≤ k by dsimp [k]; omega).trans (M.offset_ge u cuts k),
      _, by simpa [hb] using he⟩
  | some i =>
    have hb : M.block u cuts k =
        [(.stop i, halt (M.boundary u cuts k) i),
          (M.action (M.config u σ r) (σ r), M.boundary u cuts (k + 1))] := by
      simp [block, hn, hsub, h]
    have he := M.hit_block u cuts (k := k) (j := 1) (by simp [hb])
    exact ⟨M.offset u cuts k + 1, (show r ≤ k by dsimp [k]; omega).trans ((M.offset_ge u cuts k).trans (Nat.le_succ _)),
      _, by simpa [hb] using he⟩

theorem path_fair : (M.path u cuts).IsFairExecution M.tasks := by
  refine ⟨M.path_execution u cuts, ?_⟩
  intro i
  change (∀ k, ∃ m ≥ k, (M.path u cuts).TaskOccurs M.tasks i m) ∨
    (∀ k, ∃ m ≥ k, ¬ M.tasks.Enabled i ((M.path u cuts).stateAt m))
  by_cases hi : Cofinal σ i
  · left
    intro k
    obtain ⟨r, hr, eq⟩ := hi k
    obtain ⟨m, hm, t, he⟩ := M.event_action u cuts r
    exact ⟨m, hr.trans hm, _, t, he, (M.owner_action _ _).trans (congrArg some eq)⟩
  · right
    have hs : cuts.cutoff i ≠ none := fun h => hi ((cuts.never i).1 h)
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 hs
    intro k
    let j := n + (max k t + 1)
    have hj : ¬ j < n := by dsimp [j]; omega
    refine ⟨M.offset u cuts j, ?_, ?_⟩
    · exact (show k ≤ j by dsimp [j]; omega).trans (M.offset_ge u cuts j)
    · rw [path, Path.concatBlocks_stateAt_offset (M.block_nonempty u cuts) (M.block_end u cuts)]
      apply M.disabled_of_stopped
      change i ∈ (M.boundary u cuts j).stopped
      rw [boundary, ite_eq_right hj]
      exact ⟨t, by dsimp [j]; omega, ht⟩

private noncomputable abbrev run := M.path u cuts

private theorem visible_iff {a : Action n V} (hv : external M.system a = true) :
    (∃ k, ((M.run u cuts).observable M.system).get? k = some a) ↔
      ∃ k t, (M.run u cuts).events.get? k = some (a, t) := by
  let r := M.run u cuts
  let visible := fun e : Action n V × State n C => Option.guard (external M.system) e.1
  have h : r.observable M.system = r.events.filterMap visible := by
    unfold Path.observable Path.actions Word.filter
    rw [Word.filterMap_filterMap]
    rfl
  change (∃ k, (r.observable M.system).get? k = some a) ↔ _
  rw [h]
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨j, _, hj⟩ := (Word.filterMap_get?_iff ..).1 hk
    obtain ⟨⟨b,t⟩, hb, hkept⟩ := Option.bind_eq_some_iff.mp hj
    obtain ⟨rfl, _⟩ := Option.guard_eq_some_iff.mp hkept
    exact ⟨j, t, hb⟩
  · rintro ⟨j, t, hj⟩
    change r.events.get? j = some (a, t) at hj
    exact ⟨r.events.count visible j, (Word.filterMap_get?_iff ..).2
      ⟨j, rfl, by simp [hj, visible, Option.guard, hv]⟩⟩

private theorem locate_block {k : Nat} {e : Action n V × State n C}
    (he : (M.path u cuts).events.get? k = some e) :
    ∃ (b j : Nat), (M.block u cuts b)[j]? = some e := by
  obtain ⟨b, j, _, _, hb, _⟩ := Path.concatBlocks_locate
    (M.block_nonempty u cuts) (M.block_end u cuts) k
  exact ⟨b, j, hb.symm.trans he⟩

private theorem init_index {k : Nat} {i : Fin n} {v : V} {t : State n C}
    (he : (M.path u cuts).events.get? k = some (.init i v, t)) :
    k = M.offset u cuts i.val ∧ v = u i := by
  obtain ⟨b, j, hj, hpos, hb, _⟩ := Path.concatBlocks_locate
    (M.block_nonempty u cuts) (M.block_end u cuts) k
  change (M.path u cuts).events.get? k = _ at hb
  rw [he] at hb
  unfold block at hb hj
  split at hb
  · rename_i h
    rw [dite_eq_left h] at hj
    have hjs : j = 0 := by simp at hj; omega
    subst j
    have hc := Option.some.inj hb
    have ha := congrArg Prod.fst hc
    cases ha
    exact ⟨by simpa using hpos, rfl⟩
  · dsimp only at hb
    split at hb
    · cases j with
      | zero => simp [action] at hb; split at hb <;> simp_all
      | succ j => simp at hb
    · rcases j with _ | (_ | j)
      · simp at hb
      · simp [action] at hb; split at hb <;> simp_all
      · simp at hb

private theorem stop_has_cut {k : Nat} {i : Fin n} {t : State n C}
    (he : (M.path u cuts).events.get? k = some (.stop i, t)) :
    ∃ r, cuts.cutoff i = some r := by
  obtain ⟨b, j, hb⟩ := M.locate_block u cuts he
  unfold block at hb
  split at hb
  · cases j <;> simp at hb
  · dsimp only at hb
    split at hb
    · cases j with
      | zero => simp [action] at hb; split at hb <;> simp_all
      | succ j => simp at hb
    · rename_i l hs
      rcases j with _ | (_ | j)
      · have eq := congrArg Prod.fst (Option.some.inj hb)
        cases eq
        exact ⟨_, (cuts.atSlot_eq_some _ _).1 hs⟩
      · simp [action] at hb; split at hb <;> simp_all
      · simp at hb

private theorem decision_from_step {k : Nat} {i : Fin n} {v : V} {t : State n C}
    (he : (M.path u cuts).events.get? k = some (.decide i v, t)) :
    ∃ r, σ r = i ∧ M.output (M.config u σ r) i = some v := by
  obtain ⟨b, j, hb⟩ := M.locate_block u cuts he
  unfold block at hb
  split at hb
  · cases j <;> simp at hb
  · dsimp only at hb
    split at hb
    · cases j with
      | zero =>
        have h := (M.action_eq_decide ..).1 (congrArg Prod.fst (Option.some.inj hb))
        exact ⟨_, h.1, h.1 ▸ h.2⟩
      | succ j => simp at hb
    · rcases j with _ | (_ | j)
      · simp at hb
      · have h := (M.action_eq_decide ..).1 (congrArg Prod.fst (Option.some.inj hb))
        exact ⟨_, h.1, h.1 ▸ h.2⟩
      · simp at hb

private theorem init_visible {b : V} {i : Fin n} :
    external M.system (.init i b) = true := rfl

private theorem stop_visible {i : Fin n} :
    external M.system (.stop i) = true := rfl

private theorem decision_visible {b : V} {i : Fin n} :
    external M.system (.decide i b) = true := rfl

noncomputable def trace : Word (Action n V) :=
  (M.path u cuts).observable M.system

theorem trace_has_input (i : Fin n) :
    ∃ k, (M.trace u cuts).get? k = some (.init i (u i)) :=
  (M.visible_iff u cuts M.init_visible).2 ⟨_, M.event_init u cuts i⟩

/-- Filtering internal actions cannot alter an initialization value. -/
theorem trace_input_value {k : Nat} {i : Fin n} {v : V}
    (he : (M.trace u cuts).get? k = some (.init i v)) : v = u i := by
  obtain ⟨j, t, ht⟩ := (M.visible_iff u cuts M.init_visible).1 ⟨k, he⟩
  exact (M.init_index u cuts ht).2

theorem trace_wellFormed : StoppingRMWAgreement.UserWellFormed (M.trace u cuts) := by
  intro k m i v b hk hm
  let visible := fun e : Action n V × State n C => Option.guard (external M.system) e.1
  have h : M.trace u cuts = (M.path u cuts).events.filterMap visible := by
    unfold trace Path.observable Path.actions Word.filter
    rw [Word.filterMap_filterMap]
    rfl
  rw [h] at hk hm
  obtain ⟨j, rk, hj⟩ := (Word.filterMap_get?_iff ..).1 hk
  obtain ⟨l, rm, hl⟩ := (Word.filterMap_get?_iff ..).1 hm
  obtain ⟨⟨a,t⟩, ht, ha⟩ := Option.bind_eq_some_iff.mp hj
  obtain ⟨⟨a',t'⟩, ht', ha'⟩ := Option.bind_eq_some_iff.mp hl
  obtain ⟨rfl, _⟩ := Option.guard_eq_some_iff.mp ha
  obtain ⟨rfl, _⟩ := Option.guard_eq_some_iff.mp ha'
  rw [(M.init_index u cuts ht).1] at rk
  rw [(M.init_index u cuts ht').1] at rm
  exact rk.symm.trans rm

theorem cofinal_survives {i : Fin n} (hi : Cofinal σ i) :
    ¬ StoppingRMWAgreement.Stopped (M.trace u cuts) i := by
  intro hs
  obtain ⟨k, t, ht⟩ := (M.visible_iff u cuts M.stop_visible).1 hs
  obtain ⟨r, hr⟩ := M.stop_has_cut u cuts ht
  rw [(cuts.never i).2 hi] at hr
  contradiction

theorem trace_decision_iff {i : Fin n} {v : V} :
    (∃ k, (M.trace u cuts).get? k = some (.decide i v)) ↔
      ∃ r, σ r = i ∧ M.output (M.config u σ r) i = some v := by
  rw [trace, M.visible_iff u cuts M.decision_visible]
  constructor
  · rintro ⟨k, t, ht⟩
    exact M.decision_from_step u cuts ht
  · rintro ⟨r, hσ, hv⟩
    obtain ⟨k, _, t, ht⟩ := M.event_action u cuts r
    rw [(M.action_eq_decide ..).2 ⟨hσ, hσ.symm ▸ hv⟩] at ht
    exact ⟨k, t, ht⟩

theorem trace_isTrace : IsTrace M.system (M.trace u cuts) :=
  ⟨M.path u cuts, M.path_execution u cuts, rfl⟩

theorem trace_isFairTrace : IsFairTrace M.tasks (M.trace u cuts) :=
  ⟨M.path u cuts, M.path_fair u cuts, rfl⟩

/-- The §12.1 trace contract implies agreement, unanimous validity, and
termination for every cofinally scheduled process. The finite cut construction
is used for all three properties, so safety still applies to arbitrary finite
prefixes, even when their chosen continuation stops processes. -/
theorem schedule_contract
    (safety : ∀ w, IsTrace M.system w → StoppingRMWAgreement.UserWellFormed w →
      StoppingRMWAgreement.TraceSafety w)
    (termination : ∀ w, IsFairTrace M.tasks w → StoppingRMWAgreement.UserWellFormed w →
      StoppingRMWAgreement.WaitFreeTermination w)
    (u : Fin n → V) (σ : Nat → Fin n) :
    (∀ {r q v b}, M.output (M.config u σ r) (σ r) = some v →
      M.output (M.config u σ q) (σ q) = some b → v = b) ∧
    (∀ {r v b}, (∀ i, u i = b) → M.output (M.config u σ r) (σ r) = some v → v = b) ∧
    (∀ i, Cofinal σ i →
      ∃ r, σ r = i ∧ ∃ v, M.output (M.config u σ r) i = some v) := by
  let cuts := finiteCuts σ
  let w := M.trace u cuts
  have hw : StoppingRMWAgreement.UserWellFormed w := M.trace_wellFormed u cuts
  have hs := safety w (M.trace_isTrace u cuts) hw
  refine ⟨?_, ?_, ?_⟩
  · intro r q v b hv hb
    obtain ⟨k, hk⟩ := (M.trace_decision_iff u cuts).2 ⟨r, rfl, hv⟩
    obtain ⟨l, hl⟩ := (M.trace_decision_iff u cuts).2 ⟨q, rfl, hb⟩
    exact hs.agreement hk hl
  · intro r v b hu hv
    obtain ⟨k, hk⟩ := (M.trace_decision_iff u cuts).2 ⟨r, rfl, hv⟩
    exact hs.validity (fun {_ i _} hi => (M.trace_input_value u cuts hi).trans (hu i)) hk
  · intro i hi
    have allInit : StoppingRMWAgreement.AllInit w := by
      intro j
      obtain ⟨k, hk⟩ := M.trace_has_input u cuts j
      exact ⟨k, u j, hk⟩
    obtain ⟨k, v, hk⟩ := termination w (M.trace_isFairTrace u cuts) hw allInit i
      (M.cofinal_survives u cuts hi)
    obtain ⟨r, hr, hv⟩ := (M.trace_decision_iff u cuts).1 ⟨k, hk⟩
    exact ⟨r, hr, v, hv⟩

/-- The realized trace stops at most one port when every other port is cofinal. -/
theorem trace_stoppedCount_le_one (stopped : Option (Fin n))
    (hσ : ∀ j, some j ≠ stopped → Cofinal σ j) :
    StoppingRMWAgreement.stoppedCount (M.trace u cuts) ≤ 1 := by
  have onlyStopped {j : Fin n} (hj : StoppingRMWAgreement.Stopped (M.trace u cuts) j) :
      some j = stopped := by
    by_contra hne
    exact M.cofinal_survives u cuts (hσ j hne) hj
  cases stopped with
  | none =>
    have countZero : StoppingRMWAgreement.stoppedCount (M.trace u cuts) = 0 :=
      (StoppingRMWAgreement.stoppedCount_eq_zero_iff (M.trace u cuts)).mpr fun _ hj => by
        have h := onlyStopped hj
        cases h
    simp [countZero]
  | some i =>
    unfold StoppingRMWAgreement.stoppedCount
    calc
      _ ≤ ({i} : Finset (Fin n)).card := Finset.card_le_card (by
        intro j hj
        exact Finset.mem_singleton.mpr
          (Option.some.inj (onlyStopped (StoppingRMWAgreement.mem_stoppedPorts.mp hj))))
      _ = 1 := Finset.card_singleton _

/-- The §12.1 trace contract with at most one stopping failure (`FFailureTermination 1`)
implies agreement, unanimous validity, and termination for every cofinally scheduled process
whenever every actor except at most one optional `stopped` port is scheduled cofinally. -/
theorem schedule_contract_one_stop
    (safety : ∀ w, IsTrace M.system w → StoppingRMWAgreement.UserWellFormed w →
      StoppingRMWAgreement.TraceSafety w)
    (termination : ∀ w, IsFairTrace M.tasks w → StoppingRMWAgreement.UserWellFormed w →
      StoppingRMWAgreement.FFailureTermination 1 w)
    (u : Fin n → V) (σ : Nat → Fin n) :
    (∀ {r q v b}, M.output (M.config u σ r) (σ r) = some v →
      M.output (M.config u σ q) (σ q) = some b → v = b) ∧
    (∀ {r v b}, (∀ i, u i = b) → M.output (M.config u σ r) (σ r) = some v → v = b) ∧
    (∀ stopped : Option (Fin n),
      (∀ j, some j ≠ stopped → Cofinal σ j) →
      ∀ i, Cofinal σ i →
        ∃ r, σ r = i ∧ ∃ v, M.output (M.config u σ r) i = some v) := by
  let cuts := finiteCuts σ
  let w := M.trace u cuts
  have hw : StoppingRMWAgreement.UserWellFormed w := M.trace_wellFormed u cuts
  have hs := safety w (M.trace_isTrace u cuts) hw
  refine ⟨?_, ?_, ?_⟩
  · intro r q v b hv hb
    obtain ⟨k, hk⟩ := (M.trace_decision_iff u cuts).2 ⟨r, rfl, hv⟩
    obtain ⟨l, hl⟩ := (M.trace_decision_iff u cuts).2 ⟨q, rfl, hb⟩
    exact hs.agreement hk hl
  · intro r v b hu hv
    obtain ⟨k, hk⟩ := (M.trace_decision_iff u cuts).2 ⟨r, rfl, hv⟩
    exact hs.validity (fun {_ i _} hi => (M.trace_input_value u cuts hi).trans (hu i)) hk
  · intro stopped hσ i hi
    have allInit : StoppingRMWAgreement.AllInit w := by
      intro j
      obtain ⟨k, hk⟩ := M.trace_has_input u cuts j
      exact ⟨k, u j, hk⟩
    have hterm := termination w (M.trace_isFairTrace u cuts) hw
    obtain ⟨k, v, hk⟩ := hterm allInit (M.trace_stoppedCount_le_one u cuts stopped hσ) i (M.cofinal_survives u cuts hi)
    obtain ⟨r, hr, hv⟩ := (M.trace_decision_iff u cuts).1 ⟨k, hk⟩
    exact ⟨r, hr, v, hv⟩

end Machine

end DistributedAlgorithms.SharedMemory.StoppingSchedule
