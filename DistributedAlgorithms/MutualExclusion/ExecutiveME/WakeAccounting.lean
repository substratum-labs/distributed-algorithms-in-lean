import DistributedAlgorithms.MutualExclusion.ExecutiveME.MainService
import DistributedAlgorithms.MutualExclusion.ExecutiveME.AfterSweep

/-! Every sleeping process is accounted for by an active executive. -/
namespace DistributedAlgorithms.MutualExclusion.ExecutiveME

open IOA SharedMemory.LocalReplay
open scoped BigOperators

variable {n : Nat}

private theorem procWakeCredit_zero {p : ProcState} (hs : ProcShape p)
    (notWake : p.carrierTag ≠ some .wake) : procWakeMsgCredit p = 0 := by
  cases h : p.carrierTag with
  | none => exact procWakeMsgCredit_eq_zero_of_carrierTag_none hs h
  | some msg =>
    have hmsg : msg ≠ .wake := fun hm => notWake (hm ▸ h)
    rcases p with ⟨pc,buf,main,debt,sleepers,held⟩
    cases pc <;> simp [ProcState.carrierTag] at h
    case restore m =>
      obtain rfl : m = msg := h
      have empty : held = none := hs.2.2.2.2
      subst held
      cases m <;> simp_all [procWakeMsgCredit, optWakeCredit, PC.restoredMsg, msgWakeCredit]
    case execWaitStop =>
      subst held
      cases msg <;> simp_all [procWakeMsgCredit, optWakeCredit, PC.restoredMsg, msgWakeCredit]

private theorem cellWakeCredit_zero {c : CellVal n} (notWake : c ≠ .msg .wake) :
    cellWakeCredit c = 0 := by
  cases c with
  | msg msg => cases msg <;> simp_all [cellWakeCredit, msgWakeCredit]
  | _ => rfl

private theorem cellCountOrSleep_ne_wake {c : CellVal n}
    (h : c.isCountOrSleep) : c ≠ .msg .wake := by
  intro same
  subst c
  exact h

private theorem liveWake_zero_of_no_wake_tag {s : LocalConfig n}
    (hs : GlobalShape s.proc)
    (notShared : s.cell ≠ .msg .wake) (notLocal : ∀ i, (s.proc i).carrierTag ≠ some .wake) :
    liveWake s = 0 := by
  have sum0 : (∑ i : Fin n, procWakeMsgCredit (s.proc i)) = 0 :=
    Finset.sum_eq_zero fun i _ => procWakeCredit_zero (hs i) (notLocal i)
  simp [liveWake, sum0, cellWakeCredit_zero notShared]

private theorem liveWake_zero_of_tag {s : LocalConfig n}
    (hs : GlobalShape s.proc) {tag : Option Msg} (h : ActiveTag s tag)
    (notWake : tag ≠ some .wake) : liveWake s = 0 := by
  cases tag with
  | none =>
    exact liveWake_zero_of_no_wake_tag hs (cellCountOrSleep_ne_wake h.1)
      (fun i => h.2 i ▸ nofun)
  | some msg =>
    have diff : msg ≠ .wake := fun same => notWake (congrArg some same)
    rcases h.2 with ⟨cell, absent⟩ | ⟨cell, i, carried, absent⟩
    · exact liveWake_zero_of_no_wake_tag hs (by rw [cell]; simpa using diff)
        (fun j => absent j ▸ nofun)
    · apply liveWake_zero_of_no_wake_tag hs (cellCountOrSleep_ne_wake cell)
      intro j
      by_cases same : j = i
      · subst j
        rw [carried]
        simpa using diff
      · exact absent j same ▸ nofun

theorem liveWake_zero_without_waiter {s : LocalConfig n} (hs : GlobalShape s.proc)
    (phase : Phase s) (noWait : ∀ i, (s.proc i).pc ≠ .supWaitAckWake) :
    liveWake s = 0 := by
  cases phase with
  | idle cell _ _ absent =>
    exact liveWake_zero_of_no_wake_tag hs (by rw [cell]; intro impossible; cases impossible) (fun j => absent j ▸ nofun)
  | handoff _ _ _ tag =>
    exact liveWake_zero_of_tag hs tag (by decide)
  | owned o _ hshape =>
    unfold OwnerShape at hshape
    cases pc : (s.proc o).pc <;> rw [pc] at hshape
    all_goals first
      | exact False.elim hshape
      | exact False.elim (noWait o pc)
      | exact liveWake_zero_of_tag hs hshape.1 (by decide)
      | exact hshape.1.elim
          (fun h => liveWake_zero_of_tag hs h (by decide))
          (fun h => liveWake_zero_of_tag hs h (by decide))
      | exact hshape.elim
          (fun h => liveWake_zero_of_tag hs h.1 (by decide))
          (fun h => liveWake_zero_of_tag hs h.1 (by decide))
      | exact hshape.1.elim
          (fun h => liveWake_zero_of_tag hs h (by decide))
          (fun h => h.elim
            (fun hl => liveWake_zero_of_tag hs hl (by decide))
            (fun hr => liveWake_zero_of_tag hs hr (by decide)))

/-- An asleep process witnesses an active executive, even while the last GO is in flight. -/
theorem asleep_has_active_exec (hn : 2 ≤ n) {s : LocalConfig n}
    (reach : LocalSteps (initLocalConfig n) s) {i : Fin n} (asleep : (s.proc i).pc = .asleep) :
    ∃ e, isActiveExec (s.proc e) := by
  by_contra absent
  have noActive : ∀ j, ¬ isActiveExec (s.proc j) := fun j h => absent ⟨j,h⟩
  have noWait : ∀ j, (s.proc j).pc ≠ .supWaitAckWake :=
    fun j h => noActive j (.inr (.inr (.inr (.inl h))))
  have sleeping : (∑ j : Fin n, (s.proc j).sleepers) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    by_contra p
    exact noActive j (.inr (.inr (.inr (.inr (by omega)))))
  have go := liveWake_zero_without_waiter (globalShape_localSteps reach) (phase_localSteps reach) noWait
  have bal := asleep_card_eq_of_globalBal_zero (f := s.proc) (cell := s.cell)
    (congrArg Balance.sleep (globalBal_localSteps hn reach))
  have pos : 0 < asleepProcCount s.proc := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (PC.inAsleep_eq_true_iff _).mpr asleep⟩⟩
  unfold liveWake at go
  omega

end DistributedAlgorithms.MutualExclusion.ExecutiveME
