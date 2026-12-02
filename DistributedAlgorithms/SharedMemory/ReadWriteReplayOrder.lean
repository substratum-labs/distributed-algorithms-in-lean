import DistributedAlgorithms.SharedMemory.ReadWriteToSnapshot
import DistributedAlgorithms.SharedMemory.EnumerateOrderedEvents
import Mathlib.Data.Fintype.Order

namespace DistributedAlgorithms.SharedMemory.ReadWriteToSnapshot

open ReadWriteWaitFree (Schedule Cofinal)
open SnapshotToWeaklySynchronous (EmittedDecision snapshotStep setAt_self)
open RegisterTimestampLinearization (WriteHistory)

variable {n : Nat} {Addr Val Local V : Type} [DecidableEq Addr]
variable (P : ReadWriteWaitFree.Program n Addr Val Local V)
variable (inputs : Fin n → V) (σ : Schedule n)

@[ext]
structure OriginalEvent where
  time : Nat
  original : (execMicroStep P inputs σ time).isOriginalStep = true

private noncomputable def completedTag (t : Nat) : Tag n :=
  if publish : (pendingAt P inputs σ t).isSome = true then
    (completedWrite P inputs σ ⟨t, publish⟩).tag
  else
    toLex (0, σ t)

/-- Order first by effective time, with writes before the reads seeing that
frontier. Tied writes are ordered by tag and finally by actual microstep
position so different events always have distinct keys. -/
noncomputable def replayKey (event : OriginalEvent P inputs σ) :
    (Nat ×ₗ Nat) ×ₗ (Tag n ×ₗ Nat) :=
  toLex (stepLinKey P inputs σ event.time,
    toLex (completedTag P inputs σ event.time, event.time))

private theorem replayKey_injective : Function.Injective (replayKey P inputs σ) := by
  intro a b eq
  exact OriginalEvent.ext (congrArg (fun key => (ofLex (ofLex key).2).2) eq)

noncomputable instance originalEventOrder : LinearOrder (OriginalEvent P inputs σ) :=
  LinearOrder.lift' (replayKey P inputs σ) (replayKey_injective P inputs σ)

theorem originalEvent_lt_of_same_actor {a b : OriginalEvent P inputs σ}
    (earlier : a.time < b.time) (same : σ a.time = σ b.time) : a < b := by
  change replayKey P inputs σ a < replayKey P inputs σ b
  exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl
    (stepLinKey_strictMono_same_actor P inputs σ earlier same a.original))

private theorem finite_before (bound : OriginalEvent P inputs σ) :
    (Set.Iio bound).Finite := by
  let T := (ofLex (stepLinKey P inputs σ bound.time)).1
  let young := {w : PublishStep P inputs σ // selectTime P inputs σ w < T}
  let : Finite young := Finite.of_injective
    (fun w : young => (⟨selectTime P inputs σ w.val, w.property⟩ : Fin T))
    (fun a b h => Subtype.ext (selectTime_injective P inputs σ (congrArg Fin.val h)))
  let ordinary := {t : Nat // t ≤ T}
  let : Finite ordinary := Finite.of_injective
    (fun t : ordinary => (⟨t.val, Nat.lt_succ_of_le t.property⟩ : Fin (T + 1)))
    (fun _ _ h => Subtype.ext (congrArg Fin.val h))
  let times := Set.range (fun t : ordinary => t.val) ∪ Set.range (fun t : young => t.val.val)
  have finiteTimes : times.Finite := (Set.finite_range _).union (Set.finite_range _)
  let : Finite times := Set.finite_coe_iff.mpr finiteTimes
  have included (a : Set.Iio bound) : a.val.time ∈ times := by
    have lt : replayKey P inputs σ a.val < replayKey P inputs σ bound := a.property
    have leKey := (Prod.Lex.lt_iff.mp lt).elim (fun h => le_of_lt h) (fun h => le_of_eq h.1)
    have leTime : (ofLex (stepLinKey P inputs σ a.val.time)).1 ≤ T := by
      change stepLinKey P inputs σ a.val.time ≤ stepLinKey P inputs σ bound.time at leKey
      rcases (Prod.Lex.le_iff.mp leKey) with ltKey | ⟨eq, _⟩
      · exact le_of_lt ltKey
      · exact le_of_eq eq
    rcases stepLinKey_cone_bound P inputs σ leTime with ⟨_, ht⟩ | ⟨pub, ht⟩
    · exact Or.inl ⟨⟨a.val.time, ht⟩, rfl⟩
    · exact Or.inr ⟨⟨⟨a.val.time, pub⟩, ht⟩, rfl⟩
  have fin := Finite.of_injective
    (fun a : Set.Iio bound => (⟨a.val.time, included a⟩ : times))
    (fun _ _ h => Subtype.ext (OriginalEvent.ext (congrArg Subtype.val h)))
  exact Set.finite_coe_iff.mp fin

private theorem infinitely_many_originalEvents : Infinite (OriginalEvent P inputs σ) := by
  classical
  by_contra notInfinite
  let : Finite (OriginalEvent P inputs σ) := not_infinite_iff_finite.mp notInfinite
  obtain ⟨M, max⟩ := Finite.bddAbove_range (fun t : OriginalEvent P inputs σ => t.time)
  obtain ⟨i, cofinal⟩ := ReadWriteWaitFree.exists_cofinal σ
  obtain ⟨t, after, _, original⟩ := originalStep_infinitely_often P inputs σ cofinal (M + 1)
  have le : t ≤ M := max ⟨⟨t, original⟩, rfl⟩
  omega

noncomputable def orderedOriginalEvents : ℕ ≃o OriginalEvent P inputs σ :=
  let _ := infinitely_many_originalEvents P inputs σ
  enumerateOrderedEvents (finite_before P inputs σ)

/-- The scheduled actor of the replay event at each logical index. -/
noncomputable def originalSchedule : Schedule n :=
  fun k => σ ((orderedOriginalEvents P inputs σ) k).time

theorem originalSchedule_cofinal_iff (i : Fin n) :
    Cofinal (originalSchedule P inputs σ) i ↔ Cofinal σ i := by
  let order := orderedOriginalEvents P inputs σ
  constructor
  · intro cofinal s
    let short := {a : OriginalEvent P inputs σ // a.time < s}
    let : Finite short := Finite.of_injective
      (fun a : short => (⟨a.val.time, a.property⟩ : Fin s))
      (fun _ _ eq => Subtype.ext (OriginalEvent.ext (congrArg Fin.val eq)))
    obtain ⟨M, upper⟩ := Finite.bddAbove_range (fun a : short => order.symm a.val)
    obtain ⟨r, hr, actor⟩ := cofinal (M + 1)
    refine ⟨(order r).time, ?_, actor⟩
    by_contra h
    have member : order.symm (order r) ∈ Set.range (fun a : short => order.symm a.val) :=
      ⟨⟨order r, Nat.lt_of_not_ge h⟩, rfl⟩
    have le := upper member
    rw [OrderIso.symm_apply_apply] at le
    omega
  · intro cofinal r
    obtain ⟨M, upper⟩ := Finite.bddAbove_range (fun i : Fin r => (order i.val).time)
    obtain ⟨t, after, actor, isOriginal⟩ :=
      originalStep_infinitely_often P inputs σ cofinal (M + 1)
    let e : OriginalEvent P inputs σ := ⟨t, isOriginal⟩
    let s := order.symm e
    have eh : order s = e := order.apply_symm_apply e
    refine ⟨s, ?_, ?_⟩
    · by_contra h
      have member : (order s).time ∈ Set.range (fun i : Fin r => (order i.val).time) :=
        ⟨⟨s, Nat.lt_of_not_ge h⟩, rfl⟩
      have le := upper member
      rw [eh] at le
      change t ≤ M at le
      omega
    · change σ (order s).time = i
      rw [eh]
      exact actor

/-- The completed source event represented by a publication microstep. -/
def publicationEvent (w : PublishStep P inputs σ) : OriginalEvent P inputs σ :=
  ⟨w.val, by
    obtain ⟨pw, hp⟩ := Option.isSome_iff_exists.mp w.property
    have event := (execMicroStep_eq_writePublish_iff P inputs σ w.val (σ w.val)
      pw.addr pw.tag pw.val pw.next).mpr ⟨rfl, by cases pw; exact hp⟩
    rw [event]
    rfl⟩

theorem publicationEvent_lt_nonPublish_iff
    (w : PublishStep P inputs σ) (r : OriginalEvent P inputs σ)
    (ordinary : pendingAt P inputs σ r.time = none) :
    publicationEvent P inputs σ w < r ↔ (writeHistory P inputs σ).effective w ≤ r.time := by
  have noPub : ¬ (pendingAt P inputs σ r.time).isSome = true := by simp [ordinary]
  have distinct : stepLinKey P inputs σ w.val ≠ stepLinKey P inputs σ r.time := by
    intro eq
    have eqKind := congrArg (fun key => (ofLex key).2) eq
    simp [stepLinKey, w.property, noPub] at eqKind
  change replayKey P inputs σ (publicationEvent P inputs σ w) < replayKey P inputs σ r ↔ _
  rw [show replayKey P inputs σ (publicationEvent P inputs σ w) =
    toLex (stepLinKey P inputs σ w.val, toLex (completedTag P inputs σ w.val, w.val)) from rfl,
    show replayKey P inputs σ r =
    toLex (stepLinKey P inputs σ r.time, toLex (completedTag P inputs σ r.time, r.time)) from rfl,
    Prod.Lex.toLex_lt_toLex]
  simp only [distinct, false_and, or_false]
  exact stepLinKey_publish_lt_nonPublish_iff P inputs σ w ordinary

theorem publicationEvent_lt_of_tag_lt {a b : PublishStep P inputs σ}
    (same : ((writeHistory P inputs σ).write a).addr = ((writeHistory P inputs σ).write b).addr)
    (increasing : ((writeHistory P inputs σ).write a).tag < ((writeHistory P inputs σ).write b).tag) :
    publicationEvent P inputs σ a < publicationEvent P inputs σ b := by
  have leClock := (writeHistory P inputs σ).effective_le_of_lt_tag same increasing
  change toLex (stepLinKey P inputs σ a.val, toLex (completedTag P inputs σ a.val, a.val)) <
    toLex (stepLinKey P inputs σ b.val, toLex (completedTag P inputs σ b.val, b.val))
  rw [Prod.Lex.toLex_lt_toLex]
  rcases lt_or_eq_of_le leClock with earlier | equal
  · left
    simp only [stepLinKey, dite_eq_left a.property, dite_eq_left b.property,
      Prod.Lex.toLex_lt_toLex]
    exact Or.inl earlier
  · right
    constructor
    · simp only [stepLinKey, dite_eq_left a.property, dite_eq_left b.property]
      change toLex ((writeHistory P inputs σ).effective a, 0) =
        toLex ((writeHistory P inputs σ).effective b, 0)
      rw [equal]
    · simp only [completedTag, dite_eq_left a.property, dite_eq_left b.property,
        Prod.Lex.toLex_lt_toLex]
      exact Or.inl increasing

/-- The value sampled by a compiled read is the initial value or the value
of the last publication to its address before that read in the replay order. -/
theorem read_value_in_replay_order (event : OriginalEvent P inputs σ)
    {i : Fin n} {address : Addr} {value : Val} {next : Local}
    (read : execMicroStep P inputs σ event.time = .read i address value next) :
    ((∀ w : PublishStep P inputs σ,
        ((writeHistory P inputs σ).write w).addr = address →
        ¬ publicationEvent P inputs σ w < event) ∧ value = P.initHeap address) ∨
    (∃ w : PublishStep P inputs σ,
      ((writeHistory P inputs σ).write w).addr = address ∧
      publicationEvent P inputs σ w < event ∧
      value = ((writeHistory P inputs σ).write w).val ∧
      ∀ u : PublishStep P inputs σ,
        ((writeHistory P inputs σ).write u).addr = address →
        publicationEvent P inputs σ u < event →
        u = w ∨ publicationEvent P inputs σ u < publicationEvent P inputs σ w) := by
  obtain ⟨_, notPub, _, _, eq, _⟩ :=
    (execMicroStep_eq_read_iff P inputs σ event.time i address value next).mp read
  rcases readSnapshotVal_effective_characterization P inputs σ event.time address with
    ⟨absent, initial⟩ | ⟨w, best, observed, active, maximal⟩
  · left
    exact ⟨fun w hw h => absent w hw
      ((publicationEvent_lt_nonPublish_iff P inputs σ w event notPub).mp h), eq.trans initial⟩
  · right
    refine ⟨w, best.1.1,
      (publicationEvent_lt_nonPublish_iff P inputs σ w event notPub).mpr active,
      eq.trans observed, ?_⟩
    intro u hu before
    have tags := (maximal u hu
      ((publicationEvent_lt_nonPublish_iff P inputs σ u event notPub).mp before)).1
    rcases lt_or_eq_of_le tags with smaller | equal
    · exact Or.inr (publicationEvent_lt_of_tag_lt P inputs σ (hu.trans best.1.1.symm) smaller)
    · exact Or.inl ((writeHistory P inputs σ).same_addr_tag_injective
        (hu.trans best.1.1.symm) equal)

/-- A timestamp-selection step leaves the original local state unchanged. -/
def MicroStep.originalNext? : MicroStep n Addr Val Local V → Option Local
  | .read _ _ _ next | .writePublish _ _ _ _ next | .decide _ _ next | .noop _ next => some next
  | .writeSelect _ _ _ _ _ => none

def MicroStep.emitted : MicroStep n Addr Val Local V → List (EmittedDecision n V)
  | .decide i v _ => [⟨i, v⟩]
  | _ => []

theorem execConfig_succ_originalLocal (t : Nat) (i : Fin n) :
    ((execConfig P inputs σ (t + 1)).state i).localState =
      if i = σ t then (execMicroStep P inputs σ t).originalNext?.getD
        ((execConfig P inputs σ t).state i).localState
      else ((execConfig P inputs σ t).state i).localState := by
  by_cases eq : i = σ t
  · subst i
    simp only [ite_true, execConfig_succ, execMicroStep, stepMicroStep,
      snapshotStep, compileProgram, compileOp]
    cases ((execConfig P inputs σ t).state (σ t)).pending with
    | some pw => simp [MicroStep.originalNext?]
    | none => cases P.stepOp (σ t) ((execConfig P inputs σ t).state (σ t)).localState <;>
        simp [MicroStep.originalNext?]
  · rw [ite_eq_right eq, execConfig_succ_state_ne P inputs σ t eq]

theorem execConfig_succ_decisions (t : Nat) :
    (execConfig P inputs σ (t + 1)).decisions =
      (execConfig P inputs σ t).decisions ++ (execMicroStep P inputs σ t).emitted := by
  simp only [execConfig_succ, execMicroStep, stepMicroStep, snapshotStep, compileProgram, compileOp]
  cases ((execConfig P inputs σ t).state (σ t)).pending with
  | some pw => simp [MicroStep.emitted]
  | none => cases P.stepOp (σ t) ((execConfig P inputs σ t).state (σ t)).localState <;>
      simp [MicroStep.emitted]

/-- The original state of an actor is constant on any interval without one
of its completed source operations. -/
theorem originalLocal_eq_of_no_original_between (i : Fin n) {a b : Nat} (le : a ≤ b)
    (idleInterval : ∀ t, a ≤ t → t < b →
      σ t = i → (execMicroStep P inputs σ t).isOriginalStep = false) :
    ((execConfig P inputs σ b).state i).localState =
      ((execConfig P inputs σ a).state i).localState := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  induction d with
  | zero => rfl
  | succ d ih =>
    have old := ih (by omega) (fun t lo hi => idleInterval t lo (by omega))
    rw [← Nat.add_assoc, execConfig_succ_originalLocal P inputs σ]
    by_cases eq : i = σ (a + d)
    · have no := idleInterval (a + d) (by omega) (by omega) eq.symm
      have stutter : (execMicroStep P inputs σ (a + d)).originalNext? = none := by
        cases h : execMicroStep P inputs σ (a + d) <;>
          simp [h, MicroStep.isOriginalStep, MicroStep.originalNext?] at no ⊢
      simpa [eq, stutter] using old
    · simpa [eq] using old

theorem snapshot_decision_mem_iff_microStep (i : Fin n) (v : V) (bound : Nat) :
    EmittedDecision.mk i v ∈ (execConfig P inputs σ bound).decisions ↔
      ∃ t < bound, ∃ next, execMicroStep P inputs σ t = .decide i v next := by
  induction bound with
  | zero => simp [execConfig_zero, SnapshotToWeaklySynchronous.SnapshotConfig.init]
  | succ bound ih =>
    rw [execConfig_succ_decisions, List.mem_append, ih]
    have current : EmittedDecision.mk i v ∈ (execMicroStep P inputs σ bound).emitted ↔
        ∃ next, execMicroStep P inputs σ bound = .decide i v next := by
      cases execMicroStep P inputs σ bound <;> simp [MicroStep.emitted, EmittedDecision.ext_iff, eq_comm]
    rw [current]
    constructor
    · rintro (⟨t, earlier, next, h⟩ | ⟨next, h⟩)
      · exact ⟨t, Nat.lt_succ_of_lt earlier, next, h⟩
      · exact ⟨bound, Nat.lt_succ_self _, next, h⟩
    · rintro ⟨t, earlier, next, h⟩
      by_cases atBound : t = bound
      · subst t
        exact Or.inr ⟨next, h⟩
      · exact Or.inl ⟨t, by omega, next, h⟩

end DistributedAlgorithms.SharedMemory.ReadWriteToSnapshot
