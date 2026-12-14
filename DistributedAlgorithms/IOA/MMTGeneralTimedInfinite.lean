import DistributedAlgorithms.IOA.MMTGeneralTimed

/-! Infinite-action correspondence between MMT timed I/O automata and their
§23.2 general timed automaton translation `toGeneralTimed M`, preserving the
exact ordered all-action stream (including internal actions and equal-time
actions) and time-divergence admissibility in both directions. -/

namespace DistributedAlgorithms.IOA.MMTGeneralTimed

open Classical

/-! ### Public predicates and infinite all-action correspondence -/

/-- A general timed infinite run has infinitely many discrete actions (cofinal
discrete-action indices, permitting arbitrary wait subdivisions and Zeno runs). -/
def HasInfinitelyManyActions {S Act : Type} {A : GeneralTimed.Automaton S Act}
    (r : GeneralTimed.InfiniteRun A) : Prop :=
  ∀ m : Nat, ∃ j : Nat, m ≤ j ∧ ∃ a : Act, r.event j = .act a

/-- Exact ordered all-action stream correspondence between an MMT infinite run
`rM` and a translated GTA infinite run `rG`, witnessed by a strictly monotone
enumeration `f` of every discrete-action index of `rG`. -/
structure InfiniteActionMatch {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    (rM : MMT.InfiniteRun M)
    (rG : GeneralTimed.InfiniteRun (toGeneralTimed M))
    (f : Nat → Nat) : Prop where
  strictMono : StrictMono f
  event_act : ∀ k : Nat, rG.event (f k) = .act (rM.event k).action
  elapsed_eq : ∀ k : Nat, GeneralTimed.elapsed rG.event (f k) = (rM.event k).time
  surj_act : ∀ (j : Nat) (a : Action), rG.event j = .act a → ∃ k : Nat, f k = j

/-- Existence of a strictly monotone enumeration matching `rM` and `rG` on their
exact ordered all-action stream (including internal actions and distinct actions
at equal timestamps). -/
def InfiniteRunMatch {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    (rM : MMT.InfiniteRun M)
    (rG : GeneralTimed.InfiniteRun (toGeneralTimed M)) : Prop :=
  ∃ f : Nat → Nat, InfiniteActionMatch rM rG f

private theorem strictMono_le_apply {f : Nat → Nat}
    (hmono : StrictMono f) : ∀ k : Nat, k ≤ f k
  | 0 => Nat.zero_le _
  | k + 1 => by
    have ih := strictMono_le_apply hmono k
    have hlt : f k < f (k + 1) := hmono (Nat.lt_succ_self k)
    omega

/-! ### Consequences of `InfiniteActionMatch` and admissibility equivalence -/

theorem InfiniteActionMatch.le_apply {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    {rM : MMT.InfiniteRun M}
    {rG : GeneralTimed.InfiniteRun (toGeneralTimed M)}
    {f : Nat → Nat} (h : InfiniteActionMatch rM rG f) (k : Nat) :
    k ≤ f k :=
  strictMono_le_apply h.strictMono k

theorem InfiniteActionMatch.hasInfinitelyManyActions {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    {rM : MMT.InfiniteRun M}
    {rG : GeneralTimed.InfiniteRun (toGeneralTimed M)}
    {f : Nat → Nat} (h : InfiniteActionMatch rM rG f) :
    HasInfinitelyManyActions rG := by
  intro m
  exact ⟨f m, h.le_apply m, (rM.event m).action, h.event_act m⟩

theorem InfiniteRunMatch.hasInfinitelyManyActions {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    {rM : MMT.InfiniteRun M}
    {rG : GeneralTimed.InfiniteRun (toGeneralTimed M)}
    (h : InfiniteRunMatch rM rG) :
    HasInfinitelyManyActions rG := by
  obtain ⟨_, hf⟩ := h
  exact hf.hasInfinitelyManyActions

theorem InfiniteActionMatch.admissible_iff {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    {rM : MMT.InfiniteRun M}
    {rG : GeneralTimed.InfiniteRun (toGeneralTimed M)}
    {f : Nat → Nat} (h : InfiniteActionMatch rM rG f) :
    rM.Admissible ↔ rG.Admissible := by
  rw [rM.admissible_iff_events_divergent]
  constructor
  · intro hadm bound
    obtain ⟨k, hk⟩ := hadm bound
    refine ⟨f k, ?_⟩
    rw [h.elapsed_eq k]
    exact hk
  · intro hadm bound
    obtain ⟨j, hj⟩ := hadm bound
    refine ⟨j, ?_⟩
    have hmono : GeneralTimed.elapsed rG.event j ≤
        GeneralTimed.elapsed rG.event (f j) :=
      rG.elapsed_mono (h.le_apply j)
    rw [h.elapsed_eq j] at hmono
    exact lt_of_lt_of_le hj hmono

theorem InfiniteRunMatch.admissible_iff {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    {rM : MMT.InfiniteRun M}
    {rG : GeneralTimed.InfiniteRun (toGeneralTimed M)}
    (h : InfiniteRunMatch rM rG) :
    rM.Admissible ↔ rG.Admissible := by
  obtain ⟨_, hf⟩ := h
  exact hf.admissible_iff

theorem InfiniteActionMatch.observation_at {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    {rM : MMT.InfiniteRun M}
    {rG : GeneralTimed.InfiniteRun (toGeneralTimed M)}
    {f : Nat → Nat} (h : InfiniteActionMatch rM rG f) (k : Nat) :
    rG.observation (f k) =
      if GeneralTimed.visible M.base.role (rM.event k).action then
        some ((rM.event k).action, (rM.event k).time)
      else none := by
  unfold GeneralTimed.InfiniteRun.observation
  rw [h.event_act k, h.elapsed_eq k]
  rfl

theorem InfiniteActionMatch.observation_of_not_mem {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    {rM : MMT.InfiniteRun M}
    {rG : GeneralTimed.InfiniteRun (toGeneralTimed M)}
    {f : Nat → Nat} (h : InfiniteActionMatch rM rG f) {j : Nat}
    (hnot : ∀ k : Nat, f k ≠ j) :
    rG.observation j = none := by
  unfold GeneralTimed.InfiniteRun.observation
  cases he : rG.event j with
  | act a =>
    obtain ⟨k, hk⟩ := h.surj_act j a he
    exact False.elim (hnot k hk)
  | wait _ => rfl

/-! ### Forward direction: MMT infinite run to GTA infinite run -/

private structure ForwardCursor where
  step : Nat
  afterWait : Bool

private def cursorOffset (c : ForwardCursor) : Nat :=
  match c.afterWait with
  | true => 1
  | false => 0

private noncomputable def waitMid {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n} (rM : MMT.InfiniteRun M) (k : Nat) :
    ClockState State n :=
  let s := encodeConfig M (rM.cfg k)
  { state := s.state
    now := (rM.event k).time
    first := s.first
    last := s.last }

private noncomputable def cursorState {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n} (rM : MMT.InfiniteRun M)
    (c : ForwardCursor) : ClockState State n :=
  match c.afterWait with
  | true => waitMid rM c.step
  | false => encodeConfig M (rM.cfg c.step)

open Classical in
private noncomputable def cursorEvent {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n} (rM : MMT.InfiniteRun M)
    (c : ForwardCursor) : GeneralTimed.Event Action :=
  match c.afterWait with
  | true => .act (rM.event c.step).action
  | false =>
    if (rM.cfg c.step).time < (rM.event c.step).time then
      .wait ((rM.event c.step).time - (rM.cfg c.step).time)
    else
      .act (rM.event c.step).action

open Classical in
private noncomputable def nextCursor {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n} (rM : MMT.InfiniteRun M)
    (c : ForwardCursor) : ForwardCursor :=
  match c.afterWait with
  | true => ⟨c.step + 1, false⟩
  | false =>
    if (rM.cfg c.step).time < (rM.event c.step).time then
      ⟨c.step, true⟩
    else
      ⟨c.step + 1, false⟩

private noncomputable def cursorAt {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n} (rM : MMT.InfiniteRun M) :
    Nat → ForwardCursor
  | 0 => ⟨0, false⟩
  | j + 1 => nextCursor rM (cursorAt rM j)

private noncomputable def blockStart {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n} (rM : MMT.InfiniteRun M) : Nat → Nat
  | 0 => 0
  | k + 1 => blockStart rM k + (stepEvents (rM.cfg k).time (rM.event k)).length

open Classical in
private noncomputable def forwardActIndex {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n} (rM : MMT.InfiniteRun M) (k : Nat) : Nat :=
  if (rM.cfg k).time < (rM.event k).time then blockStart rM k + 1 else blockStart rM k

private theorem forward_step_of_lt {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n} (rM : MMT.InfiniteRun M) (k : Nat)
    (hlt : (rM.cfg k).time < (rM.event k).time) :
    DelayStep M (encodeConfig M (rM.cfg k))
      ((rM.event k).time - (rM.cfg k).time) (waitMid rM k) ∧
    DiscreteStep M (waitMid rM k)
      (rM.event k).action (encodeConfig M (rM.cfg (k + 1))) := by
  have hexec := mmt_step_to_gta_execution (rM.step_ok k)
    (clockRel_encodeConfig M (rM.cfg k))
    (clockRel_encodeConfig M (rM.cfg (k + 1)))
  rw [stepEvents_of_lt hlt] at hexec
  cases hexec with
  | @cons _ sMid _ _ _ hdelay hrest =>
    cases hrest with
    | cons hdisc hnil =>
      cases hnil
      have hdelay' : DelayStep M (encodeConfig M (rM.cfg k))
          ((rM.event k).time - (rM.cfg k).time) sMid := hdelay
      have hdisc' : DiscreteStep M sMid
          (rM.event k).action (encodeConfig M (rM.cfg (k + 1))) := hdisc
      have hsMid : sMid = waitMid rM k := by
        apply ClockState.ext
        · exact hdelay'.state_eq
        · dsimp only [waitMid]
          have hnow : (encodeConfig M (rM.cfg k)).now = (rM.cfg k).time := rfl
          linarith [hdelay'.now_eq, hnow]
        · exact hdelay'.first_eq
        · exact hdelay'.last_eq
      rw [hsMid] at hdelay' hdisc'
      exact ⟨hdelay', hdisc'⟩

private theorem forward_step_of_not_lt {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n} (rM : MMT.InfiniteRun M) (k : Nat)
    (hnot : ¬ (rM.cfg k).time < (rM.event k).time) :
    DiscreteStep M (encodeConfig M (rM.cfg k))
      (rM.event k).action (encodeConfig M (rM.cfg (k + 1))) := by
  have hexec := mmt_step_to_gta_execution (rM.step_ok k)
    (clockRel_encodeConfig M (rM.cfg k))
    (clockRel_encodeConfig M (rM.cfg (k + 1)))
  rw [stepEvents_of_not_lt hnot] at hexec
  cases hexec with
  | cons hdisc hnil =>
    cases hnil
    exact hdisc

private theorem cursorAt_valid {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n} (rM : MMT.InfiniteRun M) (j : Nat) :
    (cursorAt rM j).afterWait = true →
      (rM.cfg (cursorAt rM j).step).time < (rM.event (cursorAt rM j).step).time := by
  cases j with
  | zero =>
    intro h
    cases h
  | succ j =>
    dsimp only [cursorAt]
    cases cursorAt rM j with
    | mk step afterWait =>
      cases afterWait with
      | true =>
        intro h
        cases h
      | false =>
        dsimp only [nextCursor]
        by_cases hlt : (rM.cfg step).time < (rM.event step).time
        · rw [ite_eq_left hlt]
          intro _
          exact hlt
        · rw [ite_eq_right hlt]
          intro h
          cases h

private theorem cursorAt_blockStart {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n} (rM : MMT.InfiniteRun M) :
    ∀ k : Nat, cursorAt rM (blockStart rM k) = ⟨k, false⟩
  | 0 => rfl
  | k + 1 => by
    have ih := cursorAt_blockStart rM k
    dsimp only [blockStart]
    by_cases hlt : (rM.cfg k).time < (rM.event k).time
    · rw [stepEvents_of_lt hlt]
      change cursorAt rM (blockStart rM k + 1 + 1) = ⟨k + 1, false⟩
      dsimp only [cursorAt]
      rw [ih]
      have hnext : nextCursor rM ⟨k, false⟩ = ⟨k, true⟩ := by
        dsimp only [nextCursor]
        exact ite_eq_left hlt
      rw [hnext]
      rfl
    · rw [stepEvents_of_not_lt hlt]
      change cursorAt rM (blockStart rM k + 1) = ⟨k + 1, false⟩
      dsimp only [cursorAt]
      rw [ih]
      dsimp only [nextCursor]
      exact ite_eq_right hlt

private theorem index_eq_cursor_pos {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n} (rM : MMT.InfiniteRun M) :
    ∀ j : Nat, j = blockStart rM (cursorAt rM j).step + cursorOffset (cursorAt rM j)
  | 0 => rfl
  | j + 1 => by
    have ih := index_eq_cursor_pos rM j
    have hval := cursorAt_valid rM j
    dsimp only [cursorAt]
    generalize cursorAt rM j = c at ih hval ⊢
    cases c with
    | mk step afterWait =>
      cases afterWait with
      | true =>
        have hlt : (rM.cfg step).time < (rM.event step).time := hval rfl
        dsimp only [nextCursor, cursorOffset] at ih ⊢
        dsimp only [blockStart]
        rw [stepEvents_of_lt hlt]
        change j + 1 = blockStart rM step + 2 + 0
        omega
      | false =>
        dsimp only [nextCursor, cursorOffset] at ih ⊢
        by_cases hlt : (rM.cfg step).time < (rM.event step).time
        · rw [ite_eq_left hlt]
          dsimp only [cursorOffset]
          omega
        · rw [ite_eq_right hlt]
          dsimp only [cursorOffset, blockStart]
          rw [stepEvents_of_not_lt hlt]
          change j + 1 = blockStart rM step + 1 + 0
          omega

private theorem forward_step {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n} (rM : MMT.InfiniteRun M) (j : Nat) :
    GeneralTimed.Step (toGeneralTimed M)
      (cursorState rM (cursorAt rM j))
      (cursorEvent rM (cursorAt rM j))
      (cursorState rM (cursorAt rM (j + 1))) := by
  have hval := cursorAt_valid rM j
  dsimp only [cursorAt]
  generalize cursorAt rM j = c at hval ⊢
  cases c with
  | mk step afterWait =>
    cases afterWait with
    | true =>
      have hlt : (rM.cfg step).time < (rM.event step).time := hval rfl
      dsimp only [cursorState, cursorEvent, nextCursor]
      exact (forward_step_of_lt rM step hlt).2
    | false =>
      dsimp only [cursorState, cursorEvent, nextCursor]
      by_cases hlt : (rM.cfg step).time < (rM.event step).time
      · rw [ite_eq_left hlt, ite_eq_left hlt]
        dsimp only [cursorState]
        exact (forward_step_of_lt rM step hlt).1
      · rw [ite_eq_right hlt, ite_eq_right hlt]
        dsimp only [cursorState]
        exact forward_step_of_not_lt rM step hlt

private noncomputable def forwardRun {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n} (rM : MMT.InfiniteRun M) :
    GeneralTimed.InfiniteRun (toGeneralTimed M) where
  state := fun j => cursorState rM (cursorAt rM j)
  event := fun j => cursorEvent rM (cursorAt rM j)
  initial := initialState_of_mmt_initial rM.initial_ok (clockRel_encodeConfig M (rM.cfg 0))
  step := forward_step rM

private theorem forwardActIndex_lt_succ {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n} (rM : MMT.InfiniteRun M) (k : Nat) :
    forwardActIndex rM k < forwardActIndex rM (k + 1) := by
  have hnext : forwardActIndex rM k + 1 = blockStart rM (k + 1) := by
    dsimp only [forwardActIndex, blockStart]
    by_cases hlt : (rM.cfg k).time < (rM.event k).time
    · rw [ite_eq_left hlt, stepEvents_of_lt hlt]
      change blockStart rM k + 1 + 1 = blockStart rM k + 2
      omega
    · rw [ite_eq_right hlt, stepEvents_of_not_lt hlt]
      change blockStart rM k + 1 = blockStart rM k + 1
      rfl
  have hle : blockStart rM (k + 1) ≤ forwardActIndex rM (k + 1) := by
    dsimp only [forwardActIndex]
    by_cases hlt : (rM.cfg (k + 1)).time < (rM.event (k + 1)).time
    · rw [ite_eq_left hlt]
      omega
    · rw [ite_eq_right hlt]
  omega

private theorem forward_match {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n} (rM : MMT.InfiniteRun M) :
    InfiniteActionMatch rM (forwardRun rM) (forwardActIndex rM) where
  strictMono := strictMono_nat_of_lt_succ (forwardActIndex_lt_succ rM)
  event_act := by
    intro k
    dsimp only [forwardRun, forwardActIndex]
    by_cases hlt : (rM.cfg k).time < (rM.event k).time
    · rw [ite_eq_left hlt]
      dsimp only [cursorAt]
      rw [cursorAt_blockStart rM k]
      have hnext : nextCursor rM ⟨k, false⟩ = ⟨k, true⟩ := by
        dsimp only [nextCursor]
        exact ite_eq_left hlt
      rw [hnext]
      rfl
    · rw [ite_eq_right hlt]
      rw [cursorAt_blockStart rM k]
      dsimp only [cursorEvent]
      exact ite_eq_right hlt
  elapsed_eq := by
    intro k
    rw [← infiniteRun_now_eq_elapsed (forwardRun rM) (forwardActIndex rM k)]
    dsimp only [forwardRun, forwardActIndex]
    by_cases hlt : (rM.cfg k).time < (rM.event k).time
    · rw [ite_eq_left hlt]
      dsimp only [cursorAt]
      rw [cursorAt_blockStart rM k]
      have hnext : nextCursor rM ⟨k, false⟩ = ⟨k, true⟩ := by
        dsimp only [nextCursor]
        exact ite_eq_left hlt
      rw [hnext]
      rfl
    · rw [ite_eq_right hlt]
      rw [cursorAt_blockStart rM k]
      have hnow : (cursorState rM ⟨k, false⟩).now = (rM.cfg k).time := rfl
      linarith [(rM.step_ok k).time_ge, not_lt.mp hlt, hnow]
  surj_act := by
    intro j a hact
    have hpos := index_eq_cursor_pos rM j
    have hval := cursorAt_valid rM j
    dsimp only [forwardRun] at hact
    generalize cursorAt rM j = c at hpos hval hact
    cases c with
    | mk step afterWait =>
      cases afterWait with
      | true =>
        have hlt : (rM.cfg step).time < (rM.event step).time := hval rfl
        refine ⟨step, ?_⟩
        dsimp only [forwardActIndex]
        rw [ite_eq_left hlt]
        dsimp only [cursorOffset] at hpos
        omega
      | false =>
        dsimp only [cursorEvent] at hact
        by_cases hlt : (rM.cfg step).time < (rM.event step).time
        · rw [ite_eq_left hlt] at hact
          cases hact
        · refine ⟨step, ?_⟩
          dsimp only [forwardActIndex]
          rw [ite_eq_right hlt]
          dsimp only [cursorOffset] at hpos
          omega

/-- Forward translation of any MMT infinite run (including Zeno runs) to a
general timed infinite run of `toGeneralTimed M` with the exact ordered
all-action stream and equivalent admissibility. -/
theorem mmt_to_gta_infiniteRun {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    (rM : MMT.InfiniteRun M) :
    ∃ rG : GeneralTimed.InfiniteRun (toGeneralTimed M),
      InfiniteRunMatch rM rG ∧ (rM.Admissible ↔ rG.Admissible) := by
  have hmatch : InfiniteRunMatch rM (forwardRun rM) :=
    ⟨forwardActIndex rM, forward_match rM⟩
  exact ⟨forwardRun rM, hmatch, hmatch.admissible_iff⟩

/-! ### Reverse direction: GTA infinite run with cofinal actions to MMT infinite run -/

private noncomputable def nextActFrom {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    (rG : GeneralTimed.InfiniteRun (toGeneralTimed M))
    (hinf : HasInfinitelyManyActions rG) (m : Nat) : Nat :=
  Nat.find (hinf m)

private theorem nextActFrom_ge {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    (rG : GeneralTimed.InfiniteRun (toGeneralTimed M))
    (hinf : HasInfinitelyManyActions rG) (m : Nat) :
    m ≤ nextActFrom rG hinf m :=
  (Nat.find_spec (hinf m)).1

private theorem nextActFrom_isAct {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    (rG : GeneralTimed.InfiniteRun (toGeneralTimed M))
    (hinf : HasInfinitelyManyActions rG) (m : Nat) :
    ∃ a : Action, rG.event (nextActFrom rG hinf m) = .act a :=
  (Nat.find_spec (hinf m)).2

private theorem nextActFrom_min {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    (rG : GeneralTimed.InfiniteRun (toGeneralTimed M))
    (hinf : HasInfinitelyManyActions rG) (m : Nat) {j : Nat}
    (hmj : m ≤ j) (hlt : j < nextActFrom rG hinf m) (a : Action) :
    rG.event j ≠ .act a := by
  intro ha
  exact Nat.find_min (hinf m) hlt ⟨hmj, a, ha⟩

private theorem nextActFrom_le {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    (rG : GeneralTimed.InfiniteRun (toGeneralTimed M))
    (hinf : HasInfinitelyManyActions rG) (m : Nat) {j : Nat} {a : Action}
    (hmj : m ≤ j) (ha : rG.event j = .act a) :
    nextActFrom rG hinf m ≤ j :=
  Nat.find_min' (hinf m) ⟨hmj, a, ha⟩

private noncomputable def revActIndex {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    (rG : GeneralTimed.InfiniteRun (toGeneralTimed M))
    (hinf : HasInfinitelyManyActions rG) : Nat → Nat
  | 0 => nextActFrom rG hinf 0
  | k + 1 => nextActFrom rG hinf (revActIndex rG hinf k + 1)

private theorem revActIndex_lt_succ {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    (rG : GeneralTimed.InfiniteRun (toGeneralTimed M))
    (hinf : HasInfinitelyManyActions rG) (k : Nat) :
    revActIndex rG hinf k < revActIndex rG hinf (k + 1) := by
  have hge := nextActFrom_ge rG hinf (revActIndex rG hinf k + 1)
  change revActIndex rG hinf k + 1 ≤ revActIndex rG hinf (k + 1) at hge
  omega

private theorem revActIndex_strictMono {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    (rG : GeneralTimed.InfiniteRun (toGeneralTimed M))
    (hinf : HasInfinitelyManyActions rG) :
    StrictMono (revActIndex rG hinf) :=
  strictMono_nat_of_lt_succ (revActIndex_lt_succ rG hinf)

private theorem revActIndex_isAct {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    (rG : GeneralTimed.InfiniteRun (toGeneralTimed M))
    (hinf : HasInfinitelyManyActions rG) :
    ∀ k : Nat, ∃ a : Action, rG.event (revActIndex rG hinf k) = .act a
  | 0 => nextActFrom_isAct rG hinf 0
  | k + 1 => nextActFrom_isAct rG hinf (revActIndex rG hinf k + 1)

private theorem revActIndex_no_act_before_zero {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    (rG : GeneralTimed.InfiniteRun (toGeneralTimed M))
    (hinf : HasInfinitelyManyActions rG) (t : Nat)
    (hlt : t < revActIndex rG hinf 0) (a : Action) :
    rG.event t ≠ .act a :=
  nextActFrom_min rG hinf 0 (Nat.zero_le t) hlt a

private theorem revActIndex_no_act_between {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    (rG : GeneralTimed.InfiniteRun (toGeneralTimed M))
    (hinf : HasInfinitelyManyActions rG) (k t : Nat)
    (hge : revActIndex rG hinf k + 1 ≤ t)
    (hlt : t < revActIndex rG hinf (k + 1)) (a : Action) :
    rG.event t ≠ .act a :=
  nextActFrom_min rG hinf (revActIndex rG hinf k + 1) hge hlt a

private theorem revActIndex_surj {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    (rG : GeneralTimed.InfiniteRun (toGeneralTimed M))
    (hinf : HasInfinitelyManyActions rG) :
    ∀ (j : Nat) (a : Action), rG.event j = .act a → ∃ k : Nat, revActIndex rG hinf k = j := by
  intro j a hact
  have hex : ∃ k : Nat, j ≤ revActIndex rG hinf k :=
    ⟨j, strictMono_le_apply (revActIndex_strictMono rG hinf) j⟩
  have hge : j ≤ revActIndex rG hinf (Nat.find hex) :=
    Nat.find_spec hex
  generalize hk_eq : Nat.find hex = k at hge
  refine ⟨k, ?_⟩
  cases k with
  | zero =>
    have hle : revActIndex rG hinf 0 ≤ j :=
      nextActFrom_le rG hinf 0 (Nat.zero_le j) hact
    omega
  | succ k' =>
    have hnot : ¬ (j ≤ revActIndex rG hinf k') := by
      apply Nat.find_min hex
      rw [hk_eq]
      exact Nat.lt_succ_self k'
    have hle : revActIndex rG hinf (k' + 1) ≤ j :=
      nextActFrom_le rG hinf (revActIndex rG hinf k' + 1) (by omega) hact
    omega

private theorem waitRel_of_no_act {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    (rG : GeneralTimed.InfiniteRun (toGeneralTimed M))
    {i j : Nat} (hle : i ≤ j) :
    (∀ t : Nat, i ≤ t → t < j → ∀ a : Action, rG.event t ≠ .act a) →
    WaitRel M (rG.state i) (rG.state j) := by
  induction hle with
  | refl =>
    intro _
    exact WaitRel.refl (rG.state i)
  | @step m hle' ih =>
    intro hno
    have hwait : WaitRel M (rG.state i) (rG.state m) :=
      ih (fun t ht1 ht2 => hno t ht1 (Nat.lt_trans ht2 (Nat.lt_succ_self m)))
    have hstep := rG.step m
    cases he : rG.event m with
    | act a =>
      exact False.elim (hno m hle' (Nat.lt_succ_self m) a he)
    | wait d =>
      rw [he] at hstep
      have hdelay : DelayStep M (rG.state m) d (rG.state (m + 1)) := hstep
      exact WaitRel.trans hwait (WaitRel.of_delay hdelay)

private noncomputable def revAct {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    (rG : GeneralTimed.InfiniteRun (toGeneralTimed M))
    (hinf : HasInfinitelyManyActions rG) (k : Nat) : Action :=
  Classical.choose (revActIndex_isAct rG hinf k)

private theorem revAct_spec {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    (rG : GeneralTimed.InfiniteRun (toGeneralTimed M))
    (hinf : HasInfinitelyManyActions rG) (k : Nat) :
    rG.event (revActIndex rG hinf k) = .act (revAct rG hinf k) :=
  Classical.choose_spec (revActIndex_isAct rG hinf k)

private noncomputable def revCfgIdx {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    (rG : GeneralTimed.InfiniteRun (toGeneralTimed M))
    (hinf : HasInfinitelyManyActions rG) : Nat → Nat
  | 0 => 0
  | k + 1 => revActIndex rG hinf k + 1

private theorem rev_waitRel {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    (rG : GeneralTimed.InfiniteRun (toGeneralTimed M))
    (hinf : HasInfinitelyManyActions rG) (k : Nat) :
    WaitRel M (rG.state (revCfgIdx rG hinf k)) (rG.state (revActIndex rG hinf k)) := by
  cases k with
  | zero =>
    apply waitRel_of_no_act rG (Nat.zero_le _)
    intro t _ hlt a
    exact revActIndex_no_act_before_zero rG hinf t hlt a
  | succ k =>
    apply waitRel_of_no_act rG (nextActFrom_ge rG hinf (revActIndex rG hinf k + 1))
    intro t hge hlt a
    exact revActIndex_no_act_between rG hinf k t hge hlt a

private theorem rev_step {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    (rG : GeneralTimed.InfiniteRun (toGeneralTimed M))
    (hinf : HasInfinitelyManyActions rG) (k : Nat) :
    MMT.Step M
      (decodeConfig M (rG.state (revCfgIdx rG hinf k)))
      ⟨revAct rG hinf k, GeneralTimed.elapsed rG.event (revActIndex rG hinf k)⟩
      (decodeConfig M (rG.state (revCfgIdx rG hinf (k + 1)))) := by
  have hrel : ClockRel M (decodeConfig M (rG.state (revCfgIdx rG hinf k)))
      (rG.state (revCfgIdx rG hinf k)) :=
    clockRel_decodeConfig (infiniteRun_wellTimed rG (revCfgIdx rG hinf k))
  have hrel' : ClockRel M (decodeConfig M (rG.state (revActIndex rG hinf k + 1)))
      (rG.state (revActIndex rG hinf k + 1)) :=
    clockRel_decodeConfig (infiniteRun_wellTimed rG (revActIndex rG hinf k + 1))
  apply (step_iff_waitRel_discrete M hrel hrel').mpr
  have hstep := rG.step (revActIndex rG hinf k)
  rw [revAct_spec rG hinf k] at hstep
  have hdisc : DiscreteStep M (rG.state (revActIndex rG hinf k))
      (revAct rG hinf k) (rG.state (revActIndex rG hinf k + 1)) := hstep
  refine ⟨rG.state (revActIndex rG hinf k), rev_waitRel rG hinf k, ?_, hdisc⟩
  dsimp only
  linarith [infiniteRun_now_eq_elapsed rG (revActIndex rG hinf k)]

private noncomputable def reverseRun {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    (rG : GeneralTimed.InfiniteRun (toGeneralTimed M))
    (hinf : HasInfinitelyManyActions rG) :
    MMT.InfiniteRun M where
  cfg := fun k => decodeConfig M (rG.state (revCfgIdx rG hinf k))
  event := fun k => ⟨revAct rG hinf k, GeneralTimed.elapsed rG.event (revActIndex rG hinf k)⟩
  initial_ok := InitialState.decode_initial rG.initial
  step_ok := rev_step rG hinf

private theorem reverse_match {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    (rG : GeneralTimed.InfiniteRun (toGeneralTimed M))
    (hinf : HasInfinitelyManyActions rG) :
    InfiniteActionMatch (reverseRun rG hinf) rG (revActIndex rG hinf) where
  strictMono := revActIndex_strictMono rG hinf
  event_act := revAct_spec rG hinf
  elapsed_eq := fun _ => rfl
  surj_act := revActIndex_surj rG hinf

/-- Reverse translation of any general timed infinite run of `toGeneralTimed M`
with arbitrarily late discrete-action indices (including Zeno runs and runs with
arbitrary wait subdivisions or equal-time actions) to an MMT infinite run with
the exact ordered all-action stream and equivalent admissibility. -/
theorem gta_to_mmt_infiniteRun {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    (rG : GeneralTimed.InfiniteRun (toGeneralTimed M))
    (hinf : HasInfinitelyManyActions rG) :
    ∃ rM : MMT.InfiniteRun M,
      InfiniteRunMatch rM rG ∧ (rM.Admissible ↔ rG.Admissible) := by
  have hmatch : InfiniteRunMatch (reverseRun rG hinf) rG :=
    ⟨revActIndex rG hinf, reverse_match rG hinf⟩
  exact ⟨reverseRun rG hinf, hmatch, hmatch.admissible_iff⟩

end DistributedAlgorithms.IOA.MMTGeneralTimed
