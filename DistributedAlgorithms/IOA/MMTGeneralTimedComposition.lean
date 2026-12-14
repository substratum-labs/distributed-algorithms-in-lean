import DistributedAlgorithms.IOA.MMTGeneralTimed
import DistributedAlgorithms.IOA.MMTComposition

/-! Compatible binary product correspondence for the §23.2 general timed clock
translation of MMT automata: `toGeneralTimed (MMT.product A B compat)` yields
the same reachable system on the exact same event schedules as
`GeneralTimed.product (toGeneralTimed A) (toGeneralTimed B) _`. -/

namespace DistributedAlgorithms.IOA.MMTGeneralTimed

universe u

/-! ### `Fin (n + m)` vector projection and pairing -/

private abbrev addCases {n m : Nat} {α : Sort u}
    (left : Fin n → α) (right : Fin m → α) (c : Fin (n + m)) : α :=
  Fin.addCases (motive := fun _ => α) left right c

private theorem addCases_castAdd {n m : Nat} {α : Sort u}
    (left : Fin n → α) (right : Fin m → α) (i : Fin n) :
    addCases left right (Fin.castAdd m i) = left i :=
  Fin.addCases_left (motive := fun _ => α) i

private theorem addCases_natAdd {n m : Nat} {α : Sort u}
    (left : Fin n → α) (right : Fin m → α) (j : Fin m) :
    addCases left right (Fin.natAdd n j) = right j :=
  Fin.addCases_right (motive := fun _ => α) j

/-- Project the left `Fin n` slice from a `Fin (n + m)` task vector. -/
def vecLeft {n m : Nat} {α : Type} (f : Fin (n + m) → α) : Fin n → α :=
  fun c => f (Fin.castAdd m c)

/-- Project the right `Fin m` slice from a `Fin (n + m)` task vector. -/
def vecRight {n m : Nat} {α : Type} (f : Fin (n + m) → α) : Fin m → α :=
  fun d => f (Fin.natAdd n d)

/-- Combine left and right task vectors into a `Fin (n + m)` vector via `Fin.addCases`. -/
def vecPair {n m : Nat} {α : Type} (fA : Fin n → α) (fB : Fin m → α) : Fin (n + m) → α :=
  addCases fA fB

theorem vecPair_castAdd {n m : Nat} {α : Type}
    (fA : Fin n → α) (fB : Fin m → α) (c : Fin n) :
    vecPair fA fB (Fin.castAdd m c) = fA c :=
  addCases_castAdd fA fB c

theorem vecPair_natAdd {n m : Nat} {α : Type}
    (fA : Fin n → α) (fB : Fin m → α) (d : Fin m) :
    vecPair fA fB (Fin.natAdd n d) = fB d :=
  addCases_natAdd fA fB d

theorem vecLeft_pair {n m : Nat} {α : Type} (fA : Fin n → α) (fB : Fin m → α) :
    vecLeft (vecPair fA fB) = fA :=
  funext (fun c => vecPair_castAdd fA fB c)

theorem vecRight_pair {n m : Nat} {α : Type} (fA : Fin n → α) (fB : Fin m → α) :
    vecRight (vecPair fA fB) = fB :=
  funext (fun d => vecPair_natAdd fA fB d)

theorem vecPair_proj {n m : Nat} {α : Type} (f : Fin (n + m) → α) :
    vecPair (vecLeft f) (vecRight f) = f := by
  apply funext
  intro k
  induction k using Fin.addCases with
  | left c => exact vecPair_castAdd (vecLeft f) (vecRight f) c
  | right d => exact vecPair_natAdd (vecLeft f) (vecRight f) d

private theorem prod_eq_of_fst_snd {α β : Type} {x y : α × β}
    (h1 : x.1 = y.1) (h2 : x.2 = y.2) : x = y := by
  cases x
  cases y
  dsimp at h1 h2
  rw [h1, h2]

/-- Project the left component's clock state from a product clock state. -/
def projectLeft {S T : Type} {n m : Nat}
    (s : ClockState (S × T) (n + m)) : ClockState S n where
  state := s.state.1
  now := s.now
  first := vecLeft s.first
  last := vecLeft s.last

/-- Project the right component's clock state from a product clock state. -/
def projectRight {S T : Type} {n m : Nat}
    (s : ClockState (S × T) (n + m)) : ClockState T m where
  state := s.state.2
  now := s.now
  first := vecRight s.first
  last := vecRight s.last

/-- Project a product clock state to the pair of component clock states,
duplicating the shared current time `now`. -/
def splitClockState {S T : Type} {n m : Nat}
    (s : ClockState (S × T) (n + m)) : ClockState S n × ClockState T m :=
  (projectLeft s, projectRight s)

/-- Combine a pair of component clock states into a product clock state, taking
the shared current time from the left component (inverse to `splitClockState`
on pairs whose `now` clocks agree). -/
def pairClockState {S T : Type} {n m : Nat}
    (p : ClockState S n × ClockState T m) : ClockState (S × T) (n + m) where
  state := (p.1.state, p.2.state)
  now := p.1.now
  first := vecPair p.1.first p.2.first
  last := vecPair p.1.last p.2.last

theorem projectLeft_pairClockState {S T : Type} {n m : Nat}
    (p : ClockState S n × ClockState T m) :
    projectLeft (pairClockState p) = p.1 :=
  ClockState.ext rfl rfl (vecLeft_pair p.1.first p.2.first) (vecLeft_pair p.1.last p.2.last)

theorem projectRight_pairClockState {S T : Type} {n m : Nat}
    {p : ClockState S n × ClockState T m} (hnow : p.1.now = p.2.now) :
    projectRight (pairClockState p) = p.2 :=
  ClockState.ext rfl hnow (vecRight_pair p.1.first p.2.first) (vecRight_pair p.1.last p.2.last)

theorem pairClockState_splitClockState {S T : Type} {n m : Nat}
    (s : ClockState (S × T) (n + m)) :
    pairClockState (splitClockState s) = s := by
  cases s with
  | mk st now first last =>
    cases st with
    | mk sA sB =>
      exact ClockState.ext rfl rfl (vecPair_proj first) (vecPair_proj last)

theorem splitClockState_pairClockState {S T : Type} {n m : Nat}
    {p : ClockState S n × ClockState T m} (hnow : p.1.now = p.2.now) :
    splitClockState (pairClockState p) = p := by
  cases p with
  | mk sA sB =>
    have h1 : projectLeft (pairClockState (sA, sB)) = sA :=
      projectLeft_pairClockState (sA, sB)
    have h2 : projectRight (pairClockState (sA, sB)) = sB :=
      projectRight_pairClockState hnow
    dsimp [splitClockState]
    rw [h1, h2]

/-- Translating compatible MMT automata yields compatible general timed automata. -/
theorem compatible_toGeneralTimed {S T Act : Type} {n m : Nat}
    {A : MMT.Automaton S Act n} {B : MMT.Automaton T Act m}
    (compat : MMT.Compatible A B) :
    GeneralTimed.Compatible (toGeneralTimed A) (toGeneralTimed B) :=
  fun a => compat a

/-- The translated MMT product and the product of translated automata have identical roles. -/
theorem product_role_eq {S T Act : Type} {n m : Nat}
    (A : MMT.Automaton S Act n) (B : MMT.Automaton T Act m)
    (compat : MMT.Compatible A B) :
    (toGeneralTimed (MMT.product A B compat)).role =
      (GeneralTimed.product (toGeneralTimed A) (toGeneralTimed B)
        (compatible_toGeneralTimed compat)).role :=
  rfl

/-- Minimal canonical-disabled condition derived from `WellTimed`:
disabled tasks carry canonical `first = 0` and `last = none`. -/
def DisabledCanonical {State Action : Type} {n : Nat}
    (M : MMT.Automaton State Action n) (s : ClockState State n) : Prop :=
  ∀ c, ¬ MMT.taskEnabled M s.state c → s.first c = 0 ∧ s.last c = none

theorem WellTimed.toDisabledCanonical {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n} {s : ClockState State n}
    (hwt : WellTimed M s) : DisabledCanonical M s :=
  hwt.disabled_canon

theorem InitialState.toDisabledCanonical {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n} {s : ClockState State n}
    (hinit : InitialState M s) : DisabledCanonical M s :=
  hinit.2.2.2

theorem disabledCanonical_split_iff {S T Act : Type} {n m : Nat}
    (A : MMT.Automaton S Act n) (B : MMT.Automaton T Act m)
    (compat : MMT.Compatible A B) (s : ClockState (S × T) (n + m)) :
    DisabledCanonical (MMT.product A B compat) s ↔
      DisabledCanonical A (projectLeft s) ∧ DisabledCanonical B (projectRight s) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro c hdis
      exact h (Fin.castAdd m c)
        (mt (MMT.taskEnabled_left_iff A B compat s.state c).mp hdis)
    · intro d hdis
      exact h (Fin.natAdd n d)
        (mt (MMT.taskEnabled_right_iff A B compat s.state d).mp hdis)
  · intro h
    obtain ⟨hA, hB⟩ := h
    intro k hdis
    induction k using Fin.addCases with
    | left c =>
      exact hA c (mt (MMT.taskEnabled_left_iff A B compat s.state c).mpr hdis)
    | right d =>
      exact hB d (mt (MMT.taskEnabled_right_iff A B compat s.state d).mpr hdis)

theorem wellTimed_split_iff {S T Act : Type} {n m : Nat}
    (A : MMT.Automaton S Act n) (B : MMT.Automaton T Act m)
    (compat : MMT.Compatible A B) (s : ClockState (S × T) (n + m)) :
    WellTimed (MMT.product A B compat) s ↔
      WellTimed A (projectLeft s) ∧ WellTimed B (projectRight s) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · refine
        { last_consistent := fun c hen => ?_
          start_le_now := fun c hen => ?_
          disabled_canon := fun c hdis => ?_
          deadline_ok := fun c u hlast => h.deadline_ok (Fin.castAdd m c) u hlast }
      · have hlc := h.last_consistent (Fin.castAdd m c)
          ((MMT.taskEnabled_left_iff A B compat s.state c).mpr hen)
        rw [MMT.product_lower_left A B compat c, MMT.product_upper_left A B compat c] at hlc
        exact hlc
      · have hsn := h.start_le_now (Fin.castAdd m c)
          ((MMT.taskEnabled_left_iff A B compat s.state c).mpr hen)
        rw [MMT.product_lower_left A B compat c] at hsn
        exact hsn
      · exact h.disabled_canon (Fin.castAdd m c)
          (mt (MMT.taskEnabled_left_iff A B compat s.state c).mp hdis)
    · refine
        { last_consistent := fun d hen => ?_
          start_le_now := fun d hen => ?_
          disabled_canon := fun d hdis => ?_
          deadline_ok := fun d u hlast => h.deadline_ok (Fin.natAdd n d) u hlast }
      · have hlc := h.last_consistent (Fin.natAdd n d)
          ((MMT.taskEnabled_right_iff A B compat s.state d).mpr hen)
        rw [MMT.product_lower_right A B compat d, MMT.product_upper_right A B compat d] at hlc
        exact hlc
      · have hsn := h.start_le_now (Fin.natAdd n d)
          ((MMT.taskEnabled_right_iff A B compat s.state d).mpr hen)
        rw [MMT.product_lower_right A B compat d] at hsn
        exact hsn
      · exact h.disabled_canon (Fin.natAdd n d)
          (mt (MMT.taskEnabled_right_iff A B compat s.state d).mp hdis)
  · intro h
    obtain ⟨hA, hB⟩ := h
    refine
      { last_consistent := fun k hen => ?_
        start_le_now := fun k hen => ?_
        disabled_canon := fun k hdis => ?_
        deadline_ok := fun k u hlast => ?_ }
    · induction k using Fin.addCases with
      | left c =>
        have hlc := hA.last_consistent c
          ((MMT.taskEnabled_left_iff A B compat s.state c).mp hen)
        rw [MMT.product_lower_left A B compat c, MMT.product_upper_left A B compat c]
        exact hlc
      | right d =>
        have hlc := hB.last_consistent d
          ((MMT.taskEnabled_right_iff A B compat s.state d).mp hen)
        rw [MMT.product_lower_right A B compat d, MMT.product_upper_right A B compat d]
        exact hlc
    · induction k using Fin.addCases with
      | left c =>
        have hsn := hA.start_le_now c
          ((MMT.taskEnabled_left_iff A B compat s.state c).mp hen)
        rw [MMT.product_lower_left A B compat c]
        exact hsn
      | right d =>
        have hsn := hB.start_le_now d
          ((MMT.taskEnabled_right_iff A B compat s.state d).mp hen)
        rw [MMT.product_lower_right A B compat d]
        exact hsn
    · induction k using Fin.addCases with
      | left c =>
        exact hA.disabled_canon c
          (mt (MMT.taskEnabled_left_iff A B compat s.state c).mpr hdis)
      | right d =>
        exact hB.disabled_canon d
          (mt (MMT.taskEnabled_right_iff A B compat s.state d).mpr hdis)
    · induction k using Fin.addCases with
      | left c => exact hA.deadline_ok c u hlast
      | right d => exact hB.deadline_ok d u hlast

theorem wellTimed_pair_iff {S T Act : Type} {n m : Nat}
    (A : MMT.Automaton S Act n) (B : MMT.Automaton T Act m)
    (compat : MMT.Compatible A B) {p : ClockState S n × ClockState T m}
    (hnow : p.1.now = p.2.now) :
    WellTimed (MMT.product A B compat) (pairClockState p) ↔
      WellTimed A p.1 ∧ WellTimed B p.2 := by
  rw [wellTimed_split_iff A B compat (pairClockState p),
    projectLeft_pairClockState p, projectRight_pairClockState hnow]

theorem initialState_split_iff {S T Act : Type} {n m : Nat}
    (A : MMT.Automaton S Act n) (B : MMT.Automaton T Act m)
    (compat : MMT.Compatible A B) (s : ClockState (S × T) (n + m)) :
    InitialState (MMT.product A B compat) s ↔
      (GeneralTimed.product (toGeneralTimed A) (toGeneralTimed B)
        (compatible_toGeneralTimed compat)).initial (splitClockState s) := by
  constructor
  · intro h
    refine ⟨⟨h.1.1, h.2.1, ?_, ?_⟩, ⟨h.1.2, h.2.1, ?_, ?_⟩⟩
    · intro c hen
      have hpair := h.2.2.1 (Fin.castAdd m c)
        ((MMT.taskEnabled_left_iff A B compat s.state c).mpr hen)
      rw [MMT.product_lower_left A B compat c, MMT.product_upper_left A B compat c] at hpair
      exact hpair
    · intro c hdis
      exact h.2.2.2 (Fin.castAdd m c)
        (mt (MMT.taskEnabled_left_iff A B compat s.state c).mp hdis)
    · intro d hen
      have hpair := h.2.2.1 (Fin.natAdd n d)
        ((MMT.taskEnabled_right_iff A B compat s.state d).mpr hen)
      rw [MMT.product_lower_right A B compat d, MMT.product_upper_right A B compat d] at hpair
      exact hpair
    · intro d hdis
      exact h.2.2.2 (Fin.natAdd n d)
        (mt (MMT.taskEnabled_right_iff A B compat s.state d).mp hdis)
  · intro h
    obtain ⟨hA, hB⟩ := h
    refine ⟨⟨hA.1, hB.1⟩, hA.2.1, ?_, ?_⟩
    · intro k hen
      induction k using Fin.addCases with
      | left c =>
        have hpair := hA.2.2.1 c
          ((MMT.taskEnabled_left_iff A B compat s.state c).mp hen)
        rw [MMT.product_lower_left A B compat c, MMT.product_upper_left A B compat c]
        exact hpair
      | right d =>
        have hpair := hB.2.2.1 d
          ((MMT.taskEnabled_right_iff A B compat s.state d).mp hen)
        rw [MMT.product_lower_right A B compat d, MMT.product_upper_right A B compat d]
        exact hpair
    · intro k hdis
      induction k using Fin.addCases with
      | left c =>
        exact hA.2.2.2 c
          (mt (MMT.taskEnabled_left_iff A B compat s.state c).mpr hdis)
      | right d =>
        exact hB.2.2.2 d
          (mt (MMT.taskEnabled_right_iff A B compat s.state d).mpr hdis)

theorem initialState_product_now_eq {S T Act : Type} {n m : Nat}
    {A : MMT.Automaton S Act n} {B : MMT.Automaton T Act m}
    {compat : MMT.Compatible A B} {p : ClockState S n × ClockState T m}
    (hinit : (GeneralTimed.product (toGeneralTimed A) (toGeneralTimed B)
      (compatible_toGeneralTimed compat)).initial p) :
    p.1.now = p.2.now := by
  rw [hinit.1.2.1, hinit.2.2.1]

theorem initialState_pair_iff {S T Act : Type} {n m : Nat}
    (A : MMT.Automaton S Act n) (B : MMT.Automaton T Act m)
    (compat : MMT.Compatible A B) {p : ClockState S n × ClockState T m}
    (hnow : p.1.now = p.2.now) :
    InitialState (MMT.product A B compat) (pairClockState p) ↔
      (GeneralTimed.product (toGeneralTimed A) (toGeneralTimed B)
        (compatible_toGeneralTimed compat)).initial p := by
  rw [initialState_split_iff A B compat (pairClockState p),
    splitClockState_pairClockState hnow]

theorem initialState_to_product {S T Act : Type} {n m : Nat}
    {A : MMT.Automaton S Act n} {B : MMT.Automaton T Act m}
    {compat : MMT.Compatible A B} {s : ClockState (S × T) (n + m)}
    (hinit : InitialState (MMT.product A B compat) s) :
    (GeneralTimed.product (toGeneralTimed A) (toGeneralTimed B)
      (compatible_toGeneralTimed compat)).initial (splitClockState s) :=
  (initialState_split_iff A B compat s).mp hinit

theorem initialState_from_product {S T Act : Type} {n m : Nat}
    {A : MMT.Automaton S Act n} {B : MMT.Automaton T Act m}
    {compat : MMT.Compatible A B} {p : ClockState S n × ClockState T m}
    (hinit : (GeneralTimed.product (toGeneralTimed A) (toGeneralTimed B)
      (compatible_toGeneralTimed compat)).initial p) :
    InitialState (MMT.product A B compat) (pairClockState p) := by
  have hnow : p.1.now = p.2.now := initialState_product_now_eq (compat := compat) hinit
  exact (initialState_pair_iff A B compat hnow).mpr hinit

theorem delayStep_split_iff {S T Act : Type} {n m : Nat}
    (A : MMT.Automaton S Act n) (B : MMT.Automaton T Act m)
    (compat : MMT.Compatible A B)
    (s s' : ClockState (S × T) (n + m)) (d : Real) :
    DelayStep (MMT.product A B compat) s d s' ↔
      (GeneralTimed.product (toGeneralTimed A) (toGeneralTimed B)
        (compatible_toGeneralTimed compat)).delay
        (splitClockState s) d (splitClockState s') := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · exact
        { pos := h.pos
          state_eq := congrArg Prod.fst h.state_eq
          now_eq := h.now_eq
          first_eq := congrArg vecLeft h.first_eq
          last_eq := congrArg vecLeft h.last_eq
          last_guard := fun c u hlast => h.last_guard (Fin.castAdd m c) u hlast }
    · exact
        { pos := h.pos
          state_eq := congrArg Prod.snd h.state_eq
          now_eq := h.now_eq
          first_eq := congrArg vecRight h.first_eq
          last_eq := congrArg vecRight h.last_eq
          last_guard := fun j u hlast => h.last_guard (Fin.natAdd n j) u hlast }
  · intro h
    obtain ⟨hA, hB⟩ := h
    refine
      { pos := hA.pos
        state_eq := prod_eq_of_fst_snd hA.state_eq hB.state_eq
        now_eq := hA.now_eq
        first_eq := ?_
        last_eq := ?_
        last_guard := fun k u hlast => ?_ }
    · apply funext
      intro k
      induction k using Fin.addCases with
      | left c => exact congrFun hA.first_eq c
      | right j => exact congrFun hB.first_eq j
    · apply funext
      intro k
      induction k using Fin.addCases with
      | left c => exact congrFun hA.last_eq c
      | right j => exact congrFun hB.last_eq j
    · induction k using Fin.addCases with
      | left c => exact hA.last_guard c u hlast
      | right j => exact hB.last_guard j u hlast

theorem delayStep_product_now_eq {S T Act : Type} {n m : Nat}
    {A : MMT.Automaton S Act n} {B : MMT.Automaton T Act m}
    {compat : MMT.Compatible A B} {p p' : ClockState S n × ClockState T m} {d : Real}
    (hnow : p.1.now = p.2.now)
    (hdelay : (GeneralTimed.product (toGeneralTimed A) (toGeneralTimed B)
      (compatible_toGeneralTimed compat)).delay p d p') :
    p'.1.now = p'.2.now := by
  rw [hdelay.1.now_eq, hdelay.2.now_eq, hnow]

theorem delayStep_to_product {S T Act : Type} {n m : Nat}
    {A : MMT.Automaton S Act n} {B : MMT.Automaton T Act m}
    {compat : MMT.Compatible A B}
    {s s' : ClockState (S × T) (n + m)} {d : Real}
    (hdelay : DelayStep (MMT.product A B compat) s d s') :
    (GeneralTimed.product (toGeneralTimed A) (toGeneralTimed B)
      (compatible_toGeneralTimed compat)).delay
      (splitClockState s) d (splitClockState s') :=
  (delayStep_split_iff A B compat s s' d).mp hdelay

theorem delayStep_from_product {S T Act : Type} {n m : Nat}
    {A : MMT.Automaton S Act n} {B : MMT.Automaton T Act m}
    {compat : MMT.Compatible A B} {p p' : ClockState S n × ClockState T m} {d : Real}
    (hnow : p.1.now = p.2.now)
    (hdelay : (GeneralTimed.product (toGeneralTimed A) (toGeneralTimed B)
      (compatible_toGeneralTimed compat)).delay p d p') :
    DelayStep (MMT.product A B compat) (pairClockState p) d (pairClockState p') := by
  have hnow' : p'.1.now = p'.2.now := delayStep_product_now_eq (compat := compat) hnow hdelay
  rw [delayStep_split_iff A B compat (pairClockState p) (pairClockState p') d,
    splitClockState_pairClockState hnow, splitClockState_pairClockState hnow']
  exact hdelay

private theorem ioaParticipates_of_absent {State Action : Type}
    {A : IOA.Automaton State Action} {s s' : State} {a : Action}
    (habs : A.role a = .absent) (heq : s' = s) :
    IOA.Participates A s a s' := by
  simp [IOA.Participates, habs, heq]

private theorem ioaParticipates_of_present {State Action : Type}
    {A : IOA.Automaton State Action} {s s' : State} {a : Action}
    (hne : A.role a ≠ .absent) (hstep : A.step s a s') :
    IOA.Participates A s a s' := by
  simp [IOA.Participates, hne, hstep]

private theorem eq_of_ioaParticipates_absent {State Action : Type}
    {A : IOA.Automaton State Action} {s s' : State} {a : Action}
    (habs : A.role a = .absent)
    (hpart : IOA.Participates A s a s') :
    s' = s := by
  simpa [IOA.Participates, habs] using hpart

private theorem step_of_ioaParticipates_present {State Action : Type}
    {A : IOA.Automaton State Action} {s s' : State} {a : Action}
    (hne : A.role a ≠ .absent)
    (hpart : IOA.Participates A s a s') :
    A.step s a s' := by
  simpa [IOA.Participates, hne] using hpart

private theorem gtaParticipates_of_absent {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n} {s s' : ClockState State n} {a : Action}
    (habs : M.base.role a = .absent) (heq : s' = s) :
    GeneralTimed.Participates (toGeneralTimed M) s a s' := by
  simp [GeneralTimed.Participates, toGeneralTimed, habs, heq]

private theorem gtaParticipates_of_present {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n} {s s' : ClockState State n} {a : Action}
    (hne : M.base.role a ≠ .absent) (hstep : DiscreteStep M s a s') :
    GeneralTimed.Participates (toGeneralTimed M) s a s' := by
  simp [GeneralTimed.Participates, toGeneralTimed, hne, hstep]

private theorem eq_of_gtaParticipates_absent {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n} {s s' : ClockState State n} {a : Action}
    (habs : M.base.role a = .absent)
    (hpart : GeneralTimed.Participates (toGeneralTimed M) s a s') :
    s' = s := by
  simpa [GeneralTimed.Participates, toGeneralTimed, habs] using hpart

private theorem discreteStep_of_gtaParticipates_present {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n} {s s' : ClockState State n} {a : Action}
    (hne : M.base.role a ≠ .absent)
    (hpart : GeneralTimed.Participates (toGeneralTimed M) s a s') :
    DiscreteStep M s a s' := by
  simpa [GeneralTimed.Participates, toGeneralTimed, hne] using hpart

private theorem gtaParticipates_now_eq {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n} {s s' : ClockState State n} {a : Action}
    (hpart : GeneralTimed.Participates (toGeneralTimed M) s a s') :
    s'.now = s.now := by
  by_cases habs : M.base.role a = .absent
  · rw [eq_of_gtaParticipates_absent habs hpart]
  · exact (discreteStep_of_gtaParticipates_present habs hpart).now_eq

private theorem gtaParticipates_to_ioa {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n} {s s' : ClockState State n} {a : Action}
    (hpart : GeneralTimed.Participates (toGeneralTimed M) s a s') :
    IOA.Participates M.base s.state a s'.state := by
  by_cases habs : M.base.role a = .absent
  · exact ioaParticipates_of_absent habs
      (congrArg ClockState.state (eq_of_gtaParticipates_absent habs hpart))
  · exact ioaParticipates_of_present habs
      (discreteStep_of_gtaParticipates_present habs hpart).base_step

private theorem gtaParticipates_preserves_wellTimed {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n} {s s' : ClockState State n} {a : Action}
    (hwt : WellTimed M s)
    (hpart : GeneralTimed.Participates (toGeneralTimed M) s a s') :
    WellTimed M s' := by
  by_cases habs : M.base.role a = .absent
  · rw [eq_of_gtaParticipates_absent habs hpart]
    exact hwt
  · exact DiscreteStep.preserves_wellTimed hwt
      (discreteStep_of_gtaParticipates_present habs hpart)

private theorem gtaParticipates_first_guard {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n} {s s' : ClockState State n} {a : Action} {c : Fin n}
    (hpart : GeneralTimed.Participates (toGeneralTimed M) s a s')
    (ht : M.task a = some c) :
    s.first c ≤ s.now := by
  have hne : M.base.role a ≠ .absent := MMT.role_ne_absent_of_task M ht
  exact (discreteStep_of_gtaParticipates_present hne hpart).first_guard c ht

private theorem gtaParticipates_reset {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n} {s s' : ClockState State n} {a : Action} {c : Fin n}
    (hpart : GeneralTimed.Participates (toGeneralTimed M) s a s')
    (hen' : MMT.taskEnabled M s'.state c)
    (hcond : ¬ MMT.taskEnabled M s.state c ∨ M.task a = some c) :
    s'.first c = s.now + M.lower c ∧ s'.last c = addOpt s.now (M.upper c) := by
  by_cases habs : M.base.role a = .absent
  · have heq := eq_of_gtaParticipates_absent habs hpart
    cases hcond with
    | inl hdis =>
      rw [heq] at hen'
      exact False.elim (hdis hen')
    | inr ht =>
      have hnone := MMT.task_none_of_absent M habs
      rw [hnone] at ht
      cases ht
  · exact (discreteStep_of_gtaParticipates_present habs hpart).reset c hen' hcond

private theorem gtaParticipates_preserve {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n} {s s' : ClockState State n} {a : Action} {c : Fin n}
    (hpart : GeneralTimed.Participates (toGeneralTimed M) s a s')
    (hen : MMT.taskEnabled M s.state c)
    (hen' : MMT.taskEnabled M s'.state c)
    (hne : M.task a ≠ some c) :
    s'.first c = s.first c ∧ s'.last c = s.last c := by
  by_cases habs : M.base.role a = .absent
  · rw [eq_of_gtaParticipates_absent habs hpart]
    exact ⟨rfl, rfl⟩
  · exact (discreteStep_of_gtaParticipates_present habs hpart).preserve c hen hen' hne

private theorem gtaParticipates_cancel {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n} {s s' : ClockState State n} {a : Action} {c : Fin n}
    (hcanon : DisabledCanonical M s)
    (hpart : GeneralTimed.Participates (toGeneralTimed M) s a s')
    (hdis' : ¬ MMT.taskEnabled M s'.state c) :
    s'.first c = 0 ∧ s'.last c = none := by
  by_cases habs : M.base.role a = .absent
  · have heq := eq_of_gtaParticipates_absent habs hpart
    rw [heq] at hdis'
    rw [heq]
    exact hcanon c hdis'
  · exact (discreteStep_of_gtaParticipates_present habs hpart).cancel c hdis'

private theorem discreteStep_to_left {S T Act : Type} {n m : Nat}
    {A : MMT.Automaton S Act n} {B : MMT.Automaton T Act m}
    {compat : MMT.Compatible A B}
    {s s' : ClockState (S × T) (n + m)} {a : Act}
    (hcanon : DisabledCanonical (MMT.product A B compat) s)
    (hstep : DiscreteStep (MMT.product A B compat) s a s') :
    GeneralTimed.Participates (toGeneralTimed A) (projectLeft s) a (projectLeft s') := by
  by_cases hAr : A.base.role a = .absent
  · apply gtaParticipates_of_absent hAr
    have hst : s'.state.1 = s.state.1 :=
      eq_of_ioaParticipates_absent hAr hstep.base_step.2.1
    have hAnone : A.task a = none := MMT.task_none_of_absent A hAr
    have hclocks : ∀ c : Fin n,
        s'.first (Fin.castAdd m c) = s.first (Fin.castAdd m c) ∧
        s'.last (Fin.castAdd m c) = s.last (Fin.castAdd m c) := by
      intro c
      by_cases hen : MMT.taskEnabled A s.state.1 c
      · have hen' : MMT.taskEnabled A s'.state.1 c := by
          rw [hst]
          exact hen
        have hne : (MMT.product A B compat).task a ≠ some (Fin.castAdd m c) := by
          intro ht
          have hAc : A.task a = some c := (MMT.productTask_eq_castAdd_iff A B a c).mp ht
          rw [hAnone] at hAc
          cases hAc
        exact hstep.preserve (Fin.castAdd m c)
          ((MMT.taskEnabled_left_iff A B compat s.state c).mpr hen)
          ((MMT.taskEnabled_left_iff A B compat s'.state c).mpr hen')
          hne
      · have hdis' : ¬ MMT.taskEnabled A s'.state.1 c := by
          rw [hst]
          exact hen
        have hpre := hcanon (Fin.castAdd m c)
          (mt (MMT.taskEnabled_left_iff A B compat s.state c).mp hen)
        have hpost := hstep.cancel (Fin.castAdd m c)
          (mt (MMT.taskEnabled_left_iff A B compat s'.state c).mp hdis')
        exact ⟨by rw [hpost.1, hpre.1], by rw [hpost.2, hpre.2]⟩
    exact ClockState.ext hst hstep.now_eq
      (funext fun c => (hclocks c).1)
      (funext fun c => (hclocks c).2)
  · apply gtaParticipates_of_present hAr
    refine
      { base_step := step_of_ioaParticipates_present hAr hstep.base_step.2.1
        now_eq := hstep.now_eq
        first_guard := fun c ht =>
          hstep.first_guard (Fin.castAdd m c)
            ((MMT.productTask_eq_castAdd_iff A B a c).mpr ht)
        last_guard := fun c u hlast =>
          hstep.last_guard (Fin.castAdd m c) u hlast
        reset := fun c hen' hcond => ?_
        preserve := fun c hen hen' hne => ?_
        cancel := fun c hdis' =>
          hstep.cancel (Fin.castAdd m c)
            (mt (MMT.taskEnabled_left_iff A B compat s'.state c).mp hdis') }
    · have hcondP :
          ¬ MMT.taskEnabled (MMT.product A B compat) s.state (Fin.castAdd m c) ∨
          (MMT.product A B compat).task a = some (Fin.castAdd m c) := by
        cases hcond with
        | inl hdis =>
          exact Or.inl (mt (MMT.taskEnabled_left_iff A B compat s.state c).mp hdis)
        | inr ht =>
          exact Or.inr ((MMT.productTask_eq_castAdd_iff A B a c).mpr ht)
      have hres := hstep.reset (Fin.castAdd m c)
        ((MMT.taskEnabled_left_iff A B compat s'.state c).mpr hen') hcondP
      rw [MMT.product_lower_left A B compat c, MMT.product_upper_left A B compat c] at hres
      exact hres
    · have hneP : (MMT.product A B compat).task a ≠ some (Fin.castAdd m c) :=
        mt (MMT.productTask_eq_castAdd_iff A B a c).mp hne
      exact hstep.preserve (Fin.castAdd m c)
        ((MMT.taskEnabled_left_iff A B compat s.state c).mpr hen)
        ((MMT.taskEnabled_left_iff A B compat s'.state c).mpr hen')
        hneP

private theorem discreteStep_to_right {S T Act : Type} {n m : Nat}
    {A : MMT.Automaton S Act n} {B : MMT.Automaton T Act m}
    {compat : MMT.Compatible A B}
    {s s' : ClockState (S × T) (n + m)} {a : Act}
    (hcanon : DisabledCanonical (MMT.product A B compat) s)
    (hstep : DiscreteStep (MMT.product A B compat) s a s') :
    GeneralTimed.Participates (toGeneralTimed B) (projectRight s) a (projectRight s') := by
  by_cases hBr : B.base.role a = .absent
  · apply gtaParticipates_of_absent hBr
    have hst : s'.state.2 = s.state.2 :=
      eq_of_ioaParticipates_absent hBr hstep.base_step.2.2
    have hBnone : B.task a = none := MMT.task_none_of_absent B hBr
    have hclocks : ∀ d : Fin m,
        s'.first (Fin.natAdd n d) = s.first (Fin.natAdd n d) ∧
        s'.last (Fin.natAdd n d) = s.last (Fin.natAdd n d) := by
      intro d
      by_cases hen : MMT.taskEnabled B s.state.2 d
      · have hen' : MMT.taskEnabled B s'.state.2 d := by
          rw [hst]
          exact hen
        have hne : (MMT.product A B compat).task a ≠ some (Fin.natAdd n d) := by
          intro ht
          have hBd : B.task a = some d := (MMT.productTask_eq_natAdd_iff compat a d).mp ht
          rw [hBnone] at hBd
          cases hBd
        exact hstep.preserve (Fin.natAdd n d)
          ((MMT.taskEnabled_right_iff A B compat s.state d).mpr hen)
          ((MMT.taskEnabled_right_iff A B compat s'.state d).mpr hen')
          hne
      · have hdis' : ¬ MMT.taskEnabled B s'.state.2 d := by
          rw [hst]
          exact hen
        have hpre := hcanon (Fin.natAdd n d)
          (mt (MMT.taskEnabled_right_iff A B compat s.state d).mp hen)
        have hpost := hstep.cancel (Fin.natAdd n d)
          (mt (MMT.taskEnabled_right_iff A B compat s'.state d).mp hdis')
        exact ⟨by rw [hpost.1, hpre.1], by rw [hpost.2, hpre.2]⟩
    exact ClockState.ext hst hstep.now_eq
      (funext fun d => (hclocks d).1)
      (funext fun d => (hclocks d).2)
  · apply gtaParticipates_of_present hBr
    refine
      { base_step := step_of_ioaParticipates_present hBr hstep.base_step.2.2
        now_eq := hstep.now_eq
        first_guard := fun d ht =>
          hstep.first_guard (Fin.natAdd n d)
            ((MMT.productTask_eq_natAdd_iff compat a d).mpr ht)
        last_guard := fun d u hlast =>
          hstep.last_guard (Fin.natAdd n d) u hlast
        reset := fun d hen' hcond => ?_
        preserve := fun d hen hen' hne => ?_
        cancel := fun d hdis' =>
          hstep.cancel (Fin.natAdd n d)
            (mt (MMT.taskEnabled_right_iff A B compat s'.state d).mp hdis') }
    · have hcondP :
          ¬ MMT.taskEnabled (MMT.product A B compat) s.state (Fin.natAdd n d) ∨
          (MMT.product A B compat).task a = some (Fin.natAdd n d) := by
        cases hcond with
        | inl hdis =>
          exact Or.inl (mt (MMT.taskEnabled_right_iff A B compat s.state d).mp hdis)
        | inr ht =>
          exact Or.inr ((MMT.productTask_eq_natAdd_iff compat a d).mpr ht)
      have hres := hstep.reset (Fin.natAdd n d)
        ((MMT.taskEnabled_right_iff A B compat s'.state d).mpr hen') hcondP
      rw [MMT.product_lower_right A B compat d, MMT.product_upper_right A B compat d] at hres
      exact hres
    · have hneP : (MMT.product A B compat).task a ≠ some (Fin.natAdd n d) :=
        mt (MMT.productTask_eq_natAdd_iff compat a d).mp hne
      exact hstep.preserve (Fin.natAdd n d)
        ((MMT.taskEnabled_right_iff A B compat s.state d).mpr hen)
        ((MMT.taskEnabled_right_iff A B compat s'.state d).mpr hen')
        hneP

/-- Forward discrete step projection using only prestate disabled canonicality. -/
theorem discreteStep_to_product_of_disabledCanonical {S T Act : Type} {n m : Nat}
    {A : MMT.Automaton S Act n} {B : MMT.Automaton T Act m}
    {compat : MMT.Compatible A B}
    {s s' : ClockState (S × T) (n + m)} {a : Act}
    (hcanon : DisabledCanonical (MMT.product A B compat) s)
    (hstep : DiscreteStep (MMT.product A B compat) s a s') :
    (GeneralTimed.product (toGeneralTimed A) (toGeneralTimed B)
      (compatible_toGeneralTimed compat)).discrete
      (splitClockState s) a (splitClockState s') :=
  ⟨hstep.base_step.1,
    discreteStep_to_left hcanon hstep,
    discreteStep_to_right hcanon hstep⟩

/-- Reverse discrete step reconstruction on split clock states from `WellTimed` prestate. -/
theorem discreteStep_of_split {S T Act : Type} {n m : Nat}
    {A : MMT.Automaton S Act n} {B : MMT.Automaton T Act m}
    {compat : MMT.Compatible A B}
    {s s' : ClockState (S × T) (n + m)} {a : Act}
    (hwt : WellTimed (MMT.product A B compat) s)
    (hprod : (GeneralTimed.product (toGeneralTimed A) (toGeneralTimed B)
      (compatible_toGeneralTimed compat)).discrete
      (splitClockState s) a (splitClockState s')) :
    DiscreteStep (MMT.product A B compat) s a s' := by
  obtain ⟨hcomb, hpartA, hpartB⟩ := hprod
  obtain ⟨hcanonA, hcanonB⟩ :=
    (disabledCanonical_split_iff A B compat s).mp hwt.toDisabledCanonical
  refine
    { base_step := ⟨hcomb, gtaParticipates_to_ioa hpartA, gtaParticipates_to_ioa hpartB⟩
      now_eq := gtaParticipates_now_eq (s := projectLeft s) (s' := projectLeft s') hpartA
      first_guard := fun k ht => ?_
      last_guard := hwt.deadline_ok
      reset := fun k hen' hcond => ?_
      preserve := fun k hen hen' hne => ?_
      cancel := fun k hdis' => ?_ }
  · induction k using Fin.addCases with
    | left c =>
      exact gtaParticipates_first_guard (M := A) (c := c) hpartA
        ((MMT.productTask_eq_castAdd_iff A B a c).mp ht)
    | right d =>
      exact gtaParticipates_first_guard (M := B) (c := d) hpartB
        ((MMT.productTask_eq_natAdd_iff compat a d).mp ht)
  · induction k using Fin.addCases with
    | left c =>
      have hcondA : ¬ MMT.taskEnabled A s.state.1 c ∨ A.task a = some c := by
        cases hcond with
        | inl hdis => exact Or.inl (mt (MMT.taskEnabled_left_iff A B compat s.state c).mpr hdis)
        | inr ht => exact Or.inr ((MMT.productTask_eq_castAdd_iff A B a c).mp ht)
      have hres := gtaParticipates_reset hpartA
        ((MMT.taskEnabled_left_iff A B compat s'.state c).mp hen') hcondA
      rw [MMT.product_lower_left A B compat c, MMT.product_upper_left A B compat c]
      exact hres
    | right d =>
      have hcondB : ¬ MMT.taskEnabled B s.state.2 d ∨ B.task a = some d := by
        cases hcond with
        | inl hdis => exact Or.inl (mt (MMT.taskEnabled_right_iff A B compat s.state d).mpr hdis)
        | inr ht => exact Or.inr ((MMT.productTask_eq_natAdd_iff compat a d).mp ht)
      have hres := gtaParticipates_reset hpartB
        ((MMT.taskEnabled_right_iff A B compat s'.state d).mp hen') hcondB
      rw [MMT.product_lower_right A B compat d, MMT.product_upper_right A B compat d]
      exact hres
  · induction k using Fin.addCases with
    | left c =>
      exact gtaParticipates_preserve (M := A) (c := c) hpartA
        ((MMT.taskEnabled_left_iff A B compat s.state c).mp hen)
        ((MMT.taskEnabled_left_iff A B compat s'.state c).mp hen')
        (mt (MMT.productTask_eq_castAdd_iff A B a c).mpr hne)
    | right d =>
      exact gtaParticipates_preserve (M := B) (c := d) hpartB
        ((MMT.taskEnabled_right_iff A B compat s.state d).mp hen)
        ((MMT.taskEnabled_right_iff A B compat s'.state d).mp hen')
        (mt (MMT.productTask_eq_natAdd_iff compat a d).mpr hne)
  · induction k using Fin.addCases with
    | left c =>
      exact gtaParticipates_cancel (M := A) (c := c) hcanonA hpartA
        (mt (MMT.taskEnabled_left_iff A B compat s'.state c).mpr hdis')
    | right d =>
      exact gtaParticipates_cancel (M := B) (c := d) hcanonB hpartB
        (mt (MMT.taskEnabled_right_iff A B compat s'.state d).mpr hdis')

theorem discreteStep_product_now_eq {S T Act : Type} {n m : Nat}
    {A : MMT.Automaton S Act n} {B : MMT.Automaton T Act m}
    {compat : MMT.Compatible A B} {p p' : ClockState S n × ClockState T m} {a : Act}
    (hnow : p.1.now = p.2.now)
    (hdisc : (GeneralTimed.product (toGeneralTimed A) (toGeneralTimed B)
      (compatible_toGeneralTimed compat)).discrete p a p') :
    p'.1.now = p'.2.now := by
  rw [gtaParticipates_now_eq hdisc.2.1, gtaParticipates_now_eq hdisc.2.2, hnow]

theorem discreteStep_from_product {S T Act : Type} {n m : Nat}
    {A : MMT.Automaton S Act n} {B : MMT.Automaton T Act m}
    {compat : MMT.Compatible A B} {p p' : ClockState S n × ClockState T m} {a : Act}
    (hwtA : WellTimed A p.1) (hwtB : WellTimed B p.2) (hnow : p.1.now = p.2.now)
    (hdisc : (GeneralTimed.product (toGeneralTimed A) (toGeneralTimed B)
      (compatible_toGeneralTimed compat)).discrete p a p') :
    DiscreteStep (MMT.product A B compat) (pairClockState p) a (pairClockState p') := by
  have hnow' : p'.1.now = p'.2.now := discreteStep_product_now_eq (compat := compat) hnow hdisc
  have hwt : WellTimed (MMT.product A B compat) (pairClockState p) :=
    (wellTimed_pair_iff A B compat hnow).mpr ⟨hwtA, hwtB⟩
  apply discreteStep_of_split hwt
  rw [splitClockState_pairClockState hnow, splitClockState_pairClockState hnow']
  exact hdisc

private theorem gtaStep_preserves_wellTimed {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    {s s' : ClockState State n} {ev : GeneralTimed.Event Action}
    (hwt : WellTimed M s)
    (hstep : GeneralTimed.Step (toGeneralTimed M) s ev s') :
    WellTimed M s' := by
  cases ev with
  | act a => exact DiscreteStep.preserves_wellTimed hwt hstep
  | wait d => exact DelayStep.preserves_wellTimed hwt hstep

theorem step_to_product_of_disabledCanonical {S T Act : Type} {n m : Nat}
    {A : MMT.Automaton S Act n} {B : MMT.Automaton T Act m}
    {compat : MMT.Compatible A B}
    {s s' : ClockState (S × T) (n + m)} {ev : GeneralTimed.Event Act}
    (hcanon : DisabledCanonical (MMT.product A B compat) s)
    (hstep : GeneralTimed.Step (toGeneralTimed (MMT.product A B compat)) s ev s') :
    GeneralTimed.Step
      (GeneralTimed.product (toGeneralTimed A) (toGeneralTimed B)
        (compatible_toGeneralTimed compat))
      (splitClockState s) ev (splitClockState s') := by
  cases ev with
  | act a => exact discreteStep_to_product_of_disabledCanonical hcanon hstep
  | wait d => exact delayStep_to_product hstep

theorem step_to_product {S T Act : Type} {n m : Nat}
    {A : MMT.Automaton S Act n} {B : MMT.Automaton T Act m}
    {compat : MMT.Compatible A B}
    {s s' : ClockState (S × T) (n + m)} {ev : GeneralTimed.Event Act}
    (hwt : WellTimed (MMT.product A B compat) s)
    (hstep : GeneralTimed.Step (toGeneralTimed (MMT.product A B compat)) s ev s') :
    GeneralTimed.Step
      (GeneralTimed.product (toGeneralTimed A) (toGeneralTimed B)
        (compatible_toGeneralTimed compat))
      (splitClockState s) ev (splitClockState s') :=
  step_to_product_of_disabledCanonical hwt.toDisabledCanonical hstep

theorem step_of_split {S T Act : Type} {n m : Nat}
    {A : MMT.Automaton S Act n} {B : MMT.Automaton T Act m}
    {compat : MMT.Compatible A B}
    {s s' : ClockState (S × T) (n + m)} {ev : GeneralTimed.Event Act}
    (hwt : WellTimed (MMT.product A B compat) s)
    (hstep : GeneralTimed.Step
      (GeneralTimed.product (toGeneralTimed A) (toGeneralTimed B)
        (compatible_toGeneralTimed compat))
      (splitClockState s) ev (splitClockState s')) :
    GeneralTimed.Step (toGeneralTimed (MMT.product A B compat)) s ev s' := by
  cases ev with
  | act a => exact discreteStep_of_split hwt hstep
  | wait d => exact (delayStep_split_iff A B compat s s' d).mpr hstep

theorem step_split_iff {S T Act : Type} {n m : Nat}
    {A : MMT.Automaton S Act n} {B : MMT.Automaton T Act m}
    {compat : MMT.Compatible A B}
    {s s' : ClockState (S × T) (n + m)} {ev : GeneralTimed.Event Act}
    (hwt : WellTimed (MMT.product A B compat) s) :
    GeneralTimed.Step (toGeneralTimed (MMT.product A B compat)) s ev s' ↔
      GeneralTimed.Step
        (GeneralTimed.product (toGeneralTimed A) (toGeneralTimed B)
          (compatible_toGeneralTimed compat))
        (splitClockState s) ev (splitClockState s') :=
  ⟨step_to_product hwt, step_of_split hwt⟩

theorem step_product_now_eq {S T Act : Type} {n m : Nat}
    {A : MMT.Automaton S Act n} {B : MMT.Automaton T Act m}
    {compat : MMT.Compatible A B}
    {p p' : ClockState S n × ClockState T m} {ev : GeneralTimed.Event Act}
    (hnow : p.1.now = p.2.now)
    (hstep : GeneralTimed.Step
      (GeneralTimed.product (toGeneralTimed A) (toGeneralTimed B)
        (compatible_toGeneralTimed compat)) p ev p') :
    p'.1.now = p'.2.now := by
  cases ev with
  | act a => exact discreteStep_product_now_eq (compat := compat) hnow hstep
  | wait d => exact delayStep_product_now_eq (compat := compat) hnow hstep

theorem step_product_preserves_wellTimed {S T Act : Type} {n m : Nat}
    {A : MMT.Automaton S Act n} {B : MMT.Automaton T Act m}
    {compat : MMT.Compatible A B}
    {p p' : ClockState S n × ClockState T m} {ev : GeneralTimed.Event Act}
    (hwtA : WellTimed A p.1) (hwtB : WellTimed B p.2)
    (hstep : GeneralTimed.Step
      (GeneralTimed.product (toGeneralTimed A) (toGeneralTimed B)
        (compatible_toGeneralTimed compat)) p ev p') :
    WellTimed A p'.1 ∧ WellTimed B p'.2 := by
  cases ev with
  | act a =>
    exact ⟨gtaParticipates_preserves_wellTimed hwtA hstep.2.1,
      gtaParticipates_preserves_wellTimed hwtB hstep.2.2⟩
  | wait d =>
    exact ⟨DelayStep.preserves_wellTimed hwtA hstep.1,
      DelayStep.preserves_wellTimed hwtB hstep.2⟩

theorem step_from_product {S T Act : Type} {n m : Nat}
    {A : MMT.Automaton S Act n} {B : MMT.Automaton T Act m}
    {compat : MMT.Compatible A B}
    {p p' : ClockState S n × ClockState T m} {ev : GeneralTimed.Event Act}
    (hwtA : WellTimed A p.1) (hwtB : WellTimed B p.2) (hnow : p.1.now = p.2.now)
    (hstep : GeneralTimed.Step
      (GeneralTimed.product (toGeneralTimed A) (toGeneralTimed B)
        (compatible_toGeneralTimed compat)) p ev p') :
    GeneralTimed.Step (toGeneralTimed (MMT.product A B compat))
      (pairClockState p) ev (pairClockState p') := by
  cases ev with
  | act a => exact discreteStep_from_product hwtA hwtB hnow hstep
  | wait d => exact delayStep_from_product hnow hstep

theorem execution_product_preserves_now_eq {S T Act : Type} {n m : Nat}
    {A : MMT.Automaton S Act n} {B : MMT.Automaton T Act m}
    {compat : MMT.Compatible A B}
    {p p' : ClockState S n × ClockState T m} {events : List (GeneralTimed.Event Act)}
    (hnow : p.1.now = p.2.now)
    (hexec : GeneralTimed.Execution
      (GeneralTimed.product (toGeneralTimed A) (toGeneralTimed B)
        (compatible_toGeneralTimed compat)) p events p') :
    p'.1.now = p'.2.now := by
  induction hexec with
  | nil _ => exact hnow
  | @cons p q r ev tail hstep _ ih =>
    exact ih (step_product_now_eq (compat := compat) hnow hstep)

theorem execution_to_product {S T Act : Type} {n m : Nat}
    {A : MMT.Automaton S Act n} {B : MMT.Automaton T Act m}
    {compat : MMT.Compatible A B}
    {s s' : ClockState (S × T) (n + m)} {events : List (GeneralTimed.Event Act)}
    (hwt : WellTimed (MMT.product A B compat) s)
    (hexec : GeneralTimed.Execution (toGeneralTimed (MMT.product A B compat)) s events s') :
    GeneralTimed.Execution
      (GeneralTimed.product (toGeneralTimed A) (toGeneralTimed B)
        (compatible_toGeneralTimed compat))
      (splitClockState s) events (splitClockState s') := by
  induction hexec with
  | nil s => exact GeneralTimed.Execution.nil (splitClockState s)
  | @cons s t u ev tail hstep _ ih =>
    exact GeneralTimed.Execution.cons
      (step_to_product hwt hstep)
      (ih (gtaStep_preserves_wellTimed hwt hstep))

theorem execution_from_product {S T Act : Type} {n m : Nat}
    {A : MMT.Automaton S Act n} {B : MMT.Automaton T Act m}
    {compat : MMT.Compatible A B}
    {p p' : ClockState S n × ClockState T m} {events : List (GeneralTimed.Event Act)}
    (hwtA : WellTimed A p.1) (hwtB : WellTimed B p.2) (hnow : p.1.now = p.2.now)
    (hexec : GeneralTimed.Execution
      (GeneralTimed.product (toGeneralTimed A) (toGeneralTimed B)
        (compatible_toGeneralTimed compat)) p events p') :
    GeneralTimed.Execution (toGeneralTimed (MMT.product A B compat))
      (pairClockState p) events (pairClockState p') := by
  induction hexec with
  | nil p => exact GeneralTimed.Execution.nil (pairClockState p)
  | @cons p q r ev tail hstep _ ih =>
    obtain ⟨hwtA', hwtB'⟩ := step_product_preserves_wellTimed (compat := compat) hwtA hwtB hstep
    have hnow' : q.1.now = q.2.now := step_product_now_eq (compat := compat) hnow hstep
    exact GeneralTimed.Execution.cons
      (step_from_product hwtA hwtB hnow hstep)
      (ih hwtA' hwtB' hnow')

/-- Reachable paired states in the composed translated automata always have equal `now` clocks. -/
theorem finiteRun_product_now_eq {S T Act : Type} {n m : Nat}
    {A : MMT.Automaton S Act n} {B : MMT.Automaton T Act m}
    {compat : MMT.Compatible A B}
    {p₀ p' : ClockState S n × ClockState T m} {events : List (GeneralTimed.Event Act)}
    (hrun : GeneralTimed.FiniteRun
      (GeneralTimed.product (toGeneralTimed A) (toGeneralTimed B)
        (compatible_toGeneralTimed compat)) p₀ events p') :
    p'.1.now = p'.2.now :=
  execution_product_preserves_now_eq (compat := compat) (initialState_product_now_eq (compat := compat) hrun.1) hrun.2

/-- Forward finite-run correspondence preserving the exact schedule (including all delays). -/
theorem finiteRun_to_product {S T Act : Type} {n m : Nat}
    {A : MMT.Automaton S Act n} {B : MMT.Automaton T Act m}
    {compat : MMT.Compatible A B}
    {s₀ s' : ClockState (S × T) (n + m)} {events : List (GeneralTimed.Event Act)}
    (hrun : GeneralTimed.FiniteRun (toGeneralTimed (MMT.product A B compat)) s₀ events s') :
    GeneralTimed.FiniteRun
      (GeneralTimed.product (toGeneralTimed A) (toGeneralTimed B)
        (compatible_toGeneralTimed compat))
      (splitClockState s₀) events (splitClockState s') := by
  have hinit : InitialState (MMT.product A B compat) s₀ := hrun.1
  exact ⟨initialState_to_product hinit,
    execution_to_product (InitialState.wellTimed hinit) hrun.2⟩

/-- Reverse finite-run correspondence preserving the exact schedule (including all delays). -/
theorem finiteRun_from_product {S T Act : Type} {n m : Nat}
    {A : MMT.Automaton S Act n} {B : MMT.Automaton T Act m}
    {compat : MMT.Compatible A B}
    {p₀ p' : ClockState S n × ClockState T m} {events : List (GeneralTimed.Event Act)}
    (hrun : GeneralTimed.FiniteRun
      (GeneralTimed.product (toGeneralTimed A) (toGeneralTimed B)
        (compatible_toGeneralTimed compat)) p₀ events p') :
    GeneralTimed.FiniteRun (toGeneralTimed (MMT.product A B compat))
      (pairClockState p₀) events (pairClockState p') := by
  have hinitA : InitialState A p₀.1 := hrun.1.1
  have hinitB : InitialState B p₀.2 := hrun.1.2
  exact ⟨initialState_from_product (compat := compat) hrun.1,
    execution_from_product
      (InitialState.wellTimed hinitA)
      (InitialState.wellTimed hinitB)
      (initialState_product_now_eq (compat := compat) hrun.1)
      hrun.2⟩

/-- Bidirectional finite-run equivalence along `splitClockState` on the exact common schedule. -/
theorem finiteRun_split_iff {S T Act : Type} {n m : Nat}
    (A : MMT.Automaton S Act n) (B : MMT.Automaton T Act m)
    (compat : MMT.Compatible A B)
    (s₀ s' : ClockState (S × T) (n + m)) (events : List (GeneralTimed.Event Act)) :
    GeneralTimed.FiniteRun (toGeneralTimed (MMT.product A B compat)) s₀ events s' ↔
      GeneralTimed.FiniteRun
        (GeneralTimed.product (toGeneralTimed A) (toGeneralTimed B)
          (compatible_toGeneralTimed compat))
        (splitClockState s₀) events (splitClockState s') := by
  constructor
  · exact finiteRun_to_product
  · intro hrun
    have hback := finiteRun_from_product (compat := compat) hrun
    rw [pairClockState_splitClockState s₀, pairClockState_splitClockState s'] at hback
    exact hback

/-- Bidirectional finite-run equivalence on paired clock states, characterizing
reachable endpoints as pairs whose `now` clocks agree. -/
theorem finiteRun_pair_iff {S T Act : Type} {n m : Nat}
    (A : MMT.Automaton S Act n) (B : MMT.Automaton T Act m)
    (compat : MMT.Compatible A B)
    (p₀ p' : ClockState S n × ClockState T m) (events : List (GeneralTimed.Event Act)) :
    GeneralTimed.FiniteRun
      (GeneralTimed.product (toGeneralTimed A) (toGeneralTimed B)
        (compatible_toGeneralTimed compat)) p₀ events p' ↔
      GeneralTimed.FiniteRun (toGeneralTimed (MMT.product A B compat))
        (pairClockState p₀) events (pairClockState p') ∧
      p₀.1.now = p₀.2.now ∧
      p'.1.now = p'.2.now := by
  constructor
  · intro hrun
    exact ⟨finiteRun_from_product (compat := compat) hrun,
      initialState_product_now_eq (compat := compat) hrun.1,
      finiteRun_product_now_eq (compat := compat) hrun⟩
  · intro h
    obtain ⟨hrun, hnow₀, hnow'⟩ := h
    have hfwd := finiteRun_to_product hrun
    rw [splitClockState_pairClockState hnow₀, splitClockState_pairClockState hnow'] at hfwd
    exact hfwd

end DistributedAlgorithms.IOA.MMTGeneralTimed
