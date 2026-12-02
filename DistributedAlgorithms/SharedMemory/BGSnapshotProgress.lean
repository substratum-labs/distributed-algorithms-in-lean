import DistributedAlgorithms.SharedMemory.BGSnapshotSimulation
import DistributedAlgorithms.SharedMemory.StoppingSchedule

namespace DistributedAlgorithms.SharedMemory.BGSnapshotSimulation

open DistributedAlgorithms.SharedMemory.SnapshotToWeaklySynchronous

private theorem setAt_same {m : Nat} {A : Type} (f : Fin m → A) (i : Fin m) (x : A) :
    setAt f i x i = x := by simp [setAt]

/-- The input or read agreement instance for the current virtual operation. -/
def pendingKey {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (st : SimLocal n k Input Local Shared) :
    Option (InstanceKey n) :=
  match st.vstate st.cursor with
  | .uninitialized => some ⟨st.cursor, 0⟩
  | .running vlocal stepIdx _ =>
      match T.op st.cursor vlocal with
      | .read _ => some ⟨st.cursor, stepIdx + 1⟩
      | _ => none

def workKeyAt {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (st : SimLocal n k Input Local Shared) : Prop :=
  match st.mode with
  | .dispatch => True
  | .readyToPublish key _ | .inPropose key => pendingKey T st = some key

theorem workKey_reachable {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) {c : SimConfig n k Input Local Shared V}
    (hreach : SimReachable T hn inputs c) (p : Fin (k + 1)) :
    workKeyAt T (c.state p) := by
  revert p
  refine simReachable_ind T hn inputs (P := fun c => ∀ p, workKeyAt T (c.state p))
    (fun _ => trivial) ?_ hreach
  intro c p hreach ih q
  by_cases hq : q = p
  · subst q
    have hprev := ih p
    cases hm : (c.state p).mode with
    | readyToPublish key val =>
        have hw : pendingKey T (c.state p) = some key := by simpa only [workKeyAt, hm] using hprev
        cases hph : (c.state p).saPhase key <;>
          simpa [simStep, snapshotStep, bgSimProgram, simOp, workKeyAt, pendingKey, hm, hph, setAt]
            using hw
    | inPropose key =>
        have hw : pendingKey T (c.state p) = some key := by simpa only [workKeyAt, hm] using hprev
        cases hph : (c.state p).saPhase key <;>
          simp [simStep, snapshotStep, bgSimProgram, simOp, workKeyAt, pendingKey, hm, hph, setAt] <;>
          exact hw
    | dispatch =>
        cases hv : (c.state p).vstate (c.state p).cursor with
        | uninitialized =>
            cases hph : (c.state p).saPhase ⟨(c.state p).cursor, 0⟩ with
            | finalized val =>
                cases he : SafeAgreement.probeVal (fun q => (c.memory q).slots ⟨(c.state p).cursor, 0⟩) with
                | none =>
                    simp [simStep, snapshotStep, bgSimProgram, simOp, hm, hv, hph, he, setAt, workKeyAt]
                | some value =>
                    cases value <;>
                      simp [simStep, snapshotStep, bgSimProgram, simOp, hm, hv, hph, he, setAt, workKeyAt]
            | idle =>
                simp [simStep, snapshotStep, bgSimProgram, simOp, hm, hv, hph, setAt, workKeyAt, pendingKey]
            | published _ =>
                simp [simStep, snapshotStep, bgSimProgram, simOp, hm, hv, hph, workKeyAt]
            | snapshotted _ _ =>
                simp [simStep, snapshotStep, bgSimProgram, simOp, hm, hv, hph, workKeyAt]
        | running vlocal stepIdx wc =>
            cases hop : T.op (c.state p).cursor vlocal with
            | put _ _ => simp [simStep, snapshotStep, bgSimProgram, simOp, hm, hv, hop, setAt, workKeyAt]
            | noop => simp [simStep, snapshotStep, bgSimProgram, simOp, hm, hv, hop, setAt, workKeyAt]
            | decide _ _ =>
                cases he : (c.state p).emittedDecision <;>
                  simp [simStep, snapshotStep, bgSimProgram, simOp, hm, hv, hop, he, setAt, workKeyAt]
            | read _ =>
                cases hph : (c.state p).saPhase ⟨(c.state p).cursor, stepIdx + 1⟩ with
                | finalized val =>
                    cases he : SafeAgreement.probeVal (fun q => (c.memory q).slots ⟨(c.state p).cursor, stepIdx + 1⟩) with
                    | none =>
                        simp [simStep, snapshotStep, bgSimProgram, simOp, hm, hv, hop, hph, he, setAt, workKeyAt]
                    | some value =>
                        cases value <;>
                          simp [simStep, snapshotStep, bgSimProgram, simOp, hm, hv, hop, hph, he, setAt, workKeyAt]
                | idle =>
                    simp [simStep, snapshotStep, bgSimProgram, simOp, hm, hv, hop, hph, setAt, workKeyAt, pendingKey]
                | published _ =>
                    simp [simStep, snapshotStep, bgSimProgram, simOp, hm, hv, hop, hph, workKeyAt]
                | snapshotted _ _ =>
                    simp [simStep, snapshotStep, bgSimProgram, simOp, hm, hv, hop, hph, workKeyAt]
  · rw [simStep, snapshotStep_state_ne _ _ hq]
    exact ih q

/-- An upper bound on the simulator's own steps still needed to finish this visit. -/
def visitFuel {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (st : SimLocal n k Input Local Shared) : Nat :=
  match st.mode with
  | .readyToPublish _ _ => 4
  | .inPropose key =>
      match st.saPhase key with
      | .published _ => 3
      | _ => 2
  | .dispatch =>
      match st.vstate st.cursor with
      | .uninitialized =>
          match st.saPhase ⟨st.cursor, 0⟩ with
          | .idle => 4
          | _ => 1
      | .running vlocal stepIdx _ =>
          match T.op st.cursor vlocal with
          | .read _ =>
              match st.saPhase ⟨st.cursor, stepIdx + 1⟩ with
              | .idle => 5
              | _ => 1
          | _ => 1

theorem visitFuel_pos {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (st : SimLocal n k Input Local Shared) :
    0 < visitFuel T st := by
  unfold visitFuel
  split <;> repeat' first | split | decide

theorem visitFuel_step {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) {c : SimConfig n k Input Local Shared V}
    (hreach : SimReachable T hn inputs c) (p : Fin (k + 1)) :
    let st := c.state p
    let st' := (simStep T hn c p).state p
    (st'.cursor = nextCursor hn st.cursor ∧ st'.mode = .dispatch) ∨
      (st'.cursor = st.cursor ∧ visitFuel T st' < visitFuel T st) := by
  dsimp only
  have hm := modeInvariant_reachable T hn inputs hreach p
  have hw := workKey_reachable T hn inputs hreach p
  cases hmode : (c.state p).mode with
  | readyToPublish key val =>
      simp only [ModeInvariantAt, hmode] at hm
      right
      simp [simStep, snapshotStep, bgSimProgram, simOp, visitFuel, hmode, hm.1, setAt]
  | inPropose key =>
      simp only [ModeInvariantAt, hmode] at hm
      cases hph : (c.state p).saPhase key with
      | idle => simp [hph, SafeAgreement.LocalPhase.isUnsafePhase] at hm
      | finalized _ => simp [hph, SafeAgreement.LocalPhase.isUnsafePhase] at hm
      | published _ =>
          right
          simp [simStep, snapshotStep, bgSimProgram, simOp, visitFuel, hmode, hph, setAt]
      | snapshotted val saw =>
          right
          simp only [workKeyAt, hmode] at hw
          cases hv : (c.state p).vstate (c.state p).cursor with
          | uninitialized =>
              simp only [pendingKey, hv, Option.some.injEq] at hw
              subst key
              simp [simStep, snapshotStep, bgSimProgram, simOp, hmode, hph, setAt, visitFuel, hv]
          | running vlocal stepIdx wc =>
              cases hop : T.op (c.state p).cursor vlocal <;> simp [pendingKey, hv, hop] at hw
              subst key
              simp [simStep, snapshotStep, bgSimProgram, simOp, hmode, hph, setAt, visitFuel, hv, hop]
  | dispatch =>
      simp only [ModeInvariantAt, hmode] at hm
      cases hv : (c.state p).vstate (c.state p).cursor with
      | uninitialized =>
          let key : InstanceKey n := ⟨(c.state p).cursor, 0⟩
          have hs := hm key
          cases hph : (c.state p).saPhase key with
          | published _ => simp [hph, SafeAgreement.LocalPhase.isUnsafePhase] at hs
          | snapshotted _ _ => simp [hph, SafeAgreement.LocalPhase.isUnsafePhase] at hs
          | idle =>
              right
              change (c.state p).saPhase ⟨(c.state p).cursor, 0⟩ = _ at hph
              simp [simStep, snapshotStep, bgSimProgram, simOp, visitFuel, hmode, hv, hph, setAt]
          | finalized _ =>
              left
              change (c.state p).saPhase ⟨(c.state p).cursor, 0⟩ = _ at hph
              simp only [simStep, snapshotStep, bgSimProgram, simOp, hmode, hv, hph, setAt_same]
              cases (SafeAgreement.probeVal (fun q => (c.memory q).slots ⟨(c.state p).cursor, 0⟩)) with
              | none => exact ⟨rfl, rfl⟩
              | some value => cases value <;> exact ⟨rfl, rfl⟩
      | running vlocal stepIdx wc =>
          cases hop : T.op (c.state p).cursor vlocal with
          | put _ _ =>
              left
              simp [simStep, snapshotStep, bgSimProgram, simOp, hmode, hv, hop, setAt]
          | decide _ _ =>
              left
              cases he : (c.state p).emittedDecision <;>
                simp [simStep, snapshotStep, bgSimProgram, simOp, hmode, hv, hop, he, setAt]
          | noop =>
              left
              simp [simStep, snapshotStep, bgSimProgram, simOp, hmode, hv, hop, setAt]
          | read cont =>
              let key : InstanceKey n := ⟨(c.state p).cursor, stepIdx + 1⟩
              have hs := hm key
              cases hph : (c.state p).saPhase key with
              | published _ => simp [hph, SafeAgreement.LocalPhase.isUnsafePhase] at hs
              | snapshotted _ _ => simp [hph, SafeAgreement.LocalPhase.isUnsafePhase] at hs
              | idle =>
                  right
                  change (c.state p).saPhase ⟨(c.state p).cursor, stepIdx + 1⟩ = _ at hph
                  simp [simStep, snapshotStep, bgSimProgram, simOp, visitFuel, hmode, hv, hop, hph, setAt]
              | finalized _ =>
                  left
                  change (c.state p).saPhase ⟨(c.state p).cursor, stepIdx + 1⟩ = _ at hph
                  simp only [simStep, snapshotStep, bgSimProgram, simOp, hmode, hv, hop, hph, setAt_same]
                  cases (SafeAgreement.probeVal (fun q => (c.memory q).slots ⟨(c.state p).cursor, stepIdx + 1⟩)) with
                  | none => exact ⟨rfl, rfl⟩
                  | some value => cases value <;> exact ⟨rfl, rfl⟩

/-- Ignoring the steps of other simulators, a cofinal simulator eventually finishes
each cursor visit. The progress alternative permits a wrap to the same cursor for n=1. -/
private theorem eventually_advance {n m : Nat} (hn : 0 < n)
    (σ : Nat → Fin m) (p : Fin m)
    (cursor : Nat → Fin n) (fuel : Nat → Nat) (finished : Nat → Prop)
    (cofinal : ∀ t, ∃ u, t ≤ u ∧ σ u = p)
    (otherStep : ∀ t, σ t ≠ p → cursor (t + 1) = cursor t ∧ fuel (t + 1) = fuel t)
    (ownStep : ∀ t, σ t = p → (cursor (t + 1) = nextCursor hn (cursor t) ∧ finished (t + 1)) ∨
      (cursor (t + 1) = cursor t ∧ fuel (t + 1) < fuel t)) :
    ∀ t, ∃ u, t ≤ u ∧ cursor u = nextCursor hn (cursor t) ∧ finished u := by
  have stable (start len : Nat) (absent : ∀ i < len, σ (start + i) ≠ p) :
      cursor (start + len) = cursor start ∧ fuel (start + len) = fuel start := by
    induction len with
    | zero => exact ⟨rfl,rfl⟩
    | succ len ih =>
        have early := ih (fun i hi => absent i (Nat.lt_succ_of_lt hi))
        have now := otherStep (start + len) (absent len (Nat.lt_succ_self _))
        exact ⟨now.1.trans early.1, now.2.trans early.2⟩
  intro t
  generalize hsize : fuel t = size
  induction size using Nat.strongRecOn generalizing t with
  | ind size ih =>
      let event (u : Nat) := t ≤ u ∧ σ u = p
      have hex : ∃ u, event u := cofinal t
      let u := Nat.find hex
      have hu : event u := Nat.find_spec hex
      have gone : ∀ i < u - t, σ (t + i) ≠ p := by
        intro i hi eq
        have : event (t + i) := ⟨Nat.le_add_right t i, eq⟩
        exact Nat.not_lt_of_ge (Nat.find_min' hex this) (by dsimp [event] at hu; omega)
      have prior := stable t (u - t) gone
      have htu : t + (u - t) = u := by have := hu.1; omega
      rw [htu] at prior
      rcases ownStep u hu.2 with now | ⟨same, smaller⟩
      · exact ⟨u+1, Nat.le_trans hu.1 (Nat.le_succ _), now.1.trans (congrArg _ prior.1), now.2⟩
      · have hf : fuel (u + 1) < size := by omega
        obtain ⟨v, hv, after, hfini⟩ := ih _ hf (u+1) rfl
        have ht : t ≤ v := by have := hu.1; omega
        exact ⟨v, ht, after.trans (congrArg _ (same.trans prior.1)), hfini⟩

private theorem iterate_cursor_val {n : Nat} (hn : 0 < n) (steps : Nat) (j : Fin n) :
    ((nextCursor hn)^[steps] j).val = (j.val + steps) % n := by
  induction steps with
  | zero => simp [Nat.mod_eq_of_lt j.isLt]
  | succ steps ih =>
      rw [Function.iterate_succ_apply']
      change ((((nextCursor hn)^[steps] j).val) + 1) % n = _
      rw [ih, Nat.mod_add_mod, Nat.add_assoc]

theorem cofinal_visits {n m : Nat} (hn : 0 < n)
    (σ : Nat → Fin m) (p : Fin m)
    (cursor : Nat → Fin n) (fuel : Nat → Nat) (finished : Nat → Prop)
    (cofinal : ∀ t, ∃ u, t ≤ u ∧ σ u = p)
    (otherStep : ∀ t, σ t ≠ p → cursor (t + 1) = cursor t ∧ fuel (t + 1) = fuel t)
    (ownStep : ∀ t, σ t = p → (cursor (t + 1) = nextCursor hn (cursor t) ∧ finished (t + 1)) ∨
      (cursor (t + 1) = cursor t ∧ fuel (t + 1) < fuel t))
    (j : Fin n) (t : Nat) :
    ∃ u, t ≤ u ∧ cursor u = j ∧ finished u := by
  have advance := eventually_advance hn σ p cursor fuel finished cofinal otherStep ownStep
  have iterate (steps : Nat) : ∃ u, t ≤ u ∧ cursor u = (nextCursor hn)^[steps + 1] (cursor t) ∧ finished u := by
    induction steps with
    | zero => simpa using advance t
    | succ steps ih =>
        obtain ⟨v, htv, hv, _⟩ := ih
        obtain ⟨u, hvu, hu, fin⟩ := advance v
        refine ⟨u, htv.trans hvu, ?_, fin⟩
        rw [hu, hv]
        exact (Function.iterate_succ_apply' (nextCursor hn) (steps+1) (cursor t)).symm
  obtain ⟨u, htu, hu, fin⟩ := iterate (n + j.val - (cursor t).val - 1)
  refine ⟨u, htu, Fin.ext ?_, fin⟩
  rw [hu, iterate_cursor_val]
  have sum : (cursor t).val + (n + j.val - (cursor t).val - 1 + 1) = j.val + n := by
    have := (cursor t).isLt
    omega
  rw [sum, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]


open ReadWriteWaitFree (Schedule Cofinal)

/-- Physical configuration before step t of the unbounded simulator schedule. -/
def runAt {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) (σ : Schedule (k + 1)) (t : Nat) :
    SimConfig n k Input Local Shared V :=
  simRun T hn (simInit T hn inputs) (Schedule.take σ t)

section PhysicalExecution

variable {n k : Nat} {Input Local Shared V : Type}
variable (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
variable (inputs : Fin (k + 1) → Input) (σ : Schedule (k + 1))

theorem runAt_reachable (t : Nat) : SimReachable T hn inputs (runAt T hn inputs σ t) :=
  ⟨Schedule.take σ t, rfl⟩

theorem runAt_succ (t : Nat) :
    runAt T hn inputs σ (t + 1) = simStep T hn (runAt T hn inputs σ t) (σ t) := by
  unfold runAt
  rw [show Schedule.take σ (t + 1) = Schedule.take σ t ++ [σ t] from rfl,
    simRun_append, simRun_singleton]

theorem runAt_local_eq_of_absent (p : Fin (k + 1)) {s t : Nat} (hst : s ≤ t)
    (absent : ∀ u, s ≤ u → u < t → σ u ≠ p) :
    (runAt T hn inputs σ t).state p = (runAt T hn inputs σ s).state p := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hst
  induction d with
  | zero => rfl
  | succ d ih =>
      have earlier := ih (Nat.le_add_right _ _) (fun u lo hi => absent u lo (by omega))
      rw [← Nat.add_assoc, runAt_succ, simStep, snapshotStep_state_ne _ _]
      · exact earlier
      · exact (absent (s+d) (by omega) (by omega)).symm

theorem runAt_project_reaches (key : InstanceKey n) {s t : Nat} (hst : s ≤ t) :
    SafeAgreement.ReachableFrom (projectInstance (runAt T hn inputs σ s) key)
      (projectInstance (runAt T hn inputs σ t) key) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hst
  induction d with
  | zero => exact .refl
  | succ d ih =>
      rw [← Nat.add_assoc, runAt_succ]
      have owns := ownRowInvariant_reachable T hn inputs (runAt_reachable T hn inputs σ (s+d))
      rcases projectInstance_step T hn owns (σ (s+d)) key with same | ⟨_, _, step⟩
      · rw [same]
        exact ih (Nat.le_add_right _ _)
      · exact .step (ih (Nat.le_add_right _ _)) step

theorem runAt_next_own (p : Fin (k + 1)) (cofinal : Cofinal σ p) (t : Nat) :
    ∃ u, t ≤ u ∧ σ u = p ∧ (runAt T hn inputs σ u).state p = (runAt T hn inputs σ t).state p := by
  classical
  let e : ∃ u, t ≤ u ∧ σ u = p := cofinal t
  let u := Nat.find e
  have h := Nat.find_spec e
  refine ⟨u, h.1, h.2, runAt_local_eq_of_absent T hn inputs σ p h.1 ?_⟩
  intro a lower higher eq
  exact (Nat.not_lt_of_ge (Nat.find_min' e ⟨lower, eq⟩)) higher

private theorem runAt_unsafe_exits (p : Fin (k + 1)) (key : InstanceKey n)
    (cofinal : Cofinal σ p) (t : Nat) (hu : IsUnsafeAt (runAt T hn inputs σ t) p key) :
    ∃ u, t ≤ u ∧ ∃ val, ((runAt T hn inputs σ u).state p).saPhase key = .finalized val := by
  classical
  have hnext := runAt_next_own T hn inputs σ p cofinal
  have hfinal (s : Nat) {val : AgreementVal n k Input Shared} {saw : Bool}
      (mode : ((runAt T hn inputs σ s).state p).mode = .inPropose key)
      (phase : ((runAt T hn inputs σ s).state p).saPhase key = .snapshotted val saw) :
      ∃ u, s ≤ u ∧ ((runAt T hn inputs σ u).state p).saPhase key = .finalized val := by
    obtain ⟨u, lo, act, eq⟩ := hnext s
    refine ⟨u+1, lo.trans (Nat.le_succ u), ?_⟩
    rw [runAt_succ, act]
    exact (inPropose_snapshotted_step T hn (by rwa [eq]) (by rwa [eq])).2.1
  obtain ⟨mode, proposal | snapshot⟩ :=
    inPropose_cases T hn inputs (runAt_reachable T hn inputs σ t) hu
  · obtain ⟨val, phase⟩ := proposal
    obtain ⟨u, lo, act, eq⟩ := hnext t
    have step := inPropose_published_step T hn (p := p) (c := runAt T hn inputs σ u)
      (by rwa [eq]) (by rwa [eq] : ((runAt T hn inputs σ u).state p).saPhase key = .published val)
    obtain ⟨w, later, fin⟩ := hfinal (u+1)
      (by rw [runAt_succ, act]; exact step.1)
      (by rw [runAt_succ, act]; exact step.2.1)
    exact ⟨w, lo.trans ((Nat.le_succ u).trans later), val, fin⟩
  · obtain ⟨val, saw, phase⟩ := snapshot
    obtain ⟨u, lo, fin⟩ := hfinal t mode phase
    exact ⟨u, lo, val, fin⟩

theorem runAt_cofinal_eventually_safe (p : Fin (k + 1)) (key : InstanceKey n)
    (cofinal : Cofinal σ p) :
    ∃ bound, ∀ t ≥ bound, ¬ IsUnsafeAt (runAt T hn inputs σ t) p key := by
  by_cases hEverUnsafe : ∃ t, IsUnsafeAt (runAt T hn inputs σ t) p key
  · obtain ⟨t, hu⟩ := hEverUnsafe
    obtain ⟨bound, _, val, phase⟩ := runAt_unsafe_exits T hn inputs σ p key cofinal t hu
    refine ⟨bound, fun w lo hw => ?_⟩
    have wf := projectInstance_wellFormed T hn inputs (runAt_reachable T hn inputs σ bound) key
    have hm := wf.slotMatch p
    have phase' : (projectInstance (runAt T hn inputs σ bound) key).locals p =
        .finalized val := phase
    rw [phase'] at hm
    have leSlot := (runAt_project_reaches T hn inputs σ key lo).slot_le wf p
    have hUnsafe := (isUnsafeAt_iff_slot T hn inputs (runAt_reachable T hn inputs σ w) p key).mp hw
    rcases hm with backed | committed
    · have slot := leSlot.backedOff_preserved backed
      change ((runAt T hn inputs σ w).memory p).slots key = _ at slot
      rw [slot] at hUnsafe
      cases hUnsafe
    · have slot := leSlot.committed_preserved committed
      change ((runAt T hn inputs σ w).memory p).slots key = _ at slot
      rw [slot] at hUnsafe
      cases hUnsafe
  · exact ⟨0, fun t _ h => hEverUnsafe ⟨t, h⟩⟩

theorem runAt_cofinal_visits (p : Fin (k + 1)) (cofinal : Cofinal σ p) (j : Fin n) (t : Nat) :
    ∃ u, t ≤ u ∧ ((runAt T hn inputs σ u).state p).cursor = j ∧
      ((runAt T hn inputs σ u).state p).mode = .dispatch := by
  refine cofinal_visits hn σ p
    (fun t => ((runAt T hn inputs σ t).state p).cursor)
    (fun t => visitFuel T ((runAt T hn inputs σ t).state p))
    (fun t => ((runAt T hn inputs σ t).state p).mode = .dispatch)
    cofinal ?_ ?_ j t
  · intro t other
    have eq := runAt_local_eq_of_absent T hn inputs σ p (Nat.le_succ t)
      (fun a lo hi => by rwa [show a = t by omega])
    exact ⟨congrArg SimLocal.cursor eq, congrArg (visitFuel T) eq⟩
  · intro t own
    rw [runAt_succ, own]
    exact visitFuel_step T hn inputs (runAt_reachable T hn inputs σ t) p

end PhysicalExecution


section BoundedFailures

variable {n k : Nat} {Input Local Shared V : Type}
variable (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
variable (inputs : Fin (k + 1) → Input) (σ : Schedule (k + 1))

private theorem uniform_finset_bound {A : Type} (S : Finset A) (P : A → Nat → Prop)
    (h : ∀ a ∈ S, ∃ b, ∀ t ≥ b, P a t) :
    ∃ b, ∀ a ∈ S, ∀ t ≥ b, P a t := by
  classical
  let bound (a : A) (ha : a ∈ S) := Classical.choose (h a ha)
  let tagged := S.attach
  refine ⟨tagged.sup (fun a => bound a.val a.property), ?_⟩
  intro a ha t ht
  have hmem : (⟨a, ha⟩ : {x // x ∈ S}) ∈ tagged := Finset.mem_attach _ _
  have hab : bound a ha ≤ tagged.sup (fun a => bound a.val a.property) := Finset.le_sup (f := fun a => bound a.val a.property) hmem
  exact Classical.choose_spec (h a ha) t (hab.trans ht)

private theorem finite_stop_time (p : Fin (k + 1)) (notCofinal : ¬ Cofinal σ p) :
    ∃ b, ∀ t ≥ b, σ t ≠ p := by
  classical
  change ¬ (∀ t, ∃ u, t ≤ u ∧ σ u = p) at notCofinal
  push Not at notCofinal
  exact notCofinal

/-- Outside at most k virtual actors, every individual safe-agreement instance
eventually stays free of unsafe proposals. Each stopped physical simulator can
hold one pending instance, and every continuing simulator clears each unsafe phase. -/
theorem runAt_bounded_permanent_blocks (stopped : Finset (Fin (k + 1)))
    (few : stopped.card ≤ k) (active : ∀ p, p ∉ stopped → Cofinal σ p) :
    ∃ blocked : Finset (Fin n), blocked.card ≤ k ∧
      ∀ key : InstanceKey n, key.vproc ∉ blocked →
        ∃ b, ∀ t ≥ b, ∀ p, ¬ IsUnsafeAt (runAt T hn inputs σ t) p key := by
  classical
  let crashed := stopped.filter (fun p => ¬ Cofinal σ p)
  have alive (p : Fin (k + 1)) (hp : p ∉ crashed) : Cofinal σ p := by
    by_cases dead : Cofinal σ p
    · exact dead
    · exact False.elim (hp (Finset.mem_filter.mpr ⟨by
        by_contra h; exact dead (active p h), dead⟩))
  obtain ⟨s, stoppedAfter⟩ := uniform_finset_bound crashed (fun p t => σ t ≠ p)
    (fun p hp => finite_stop_time σ p (Finset.mem_filter.mp hp).2)
  let covers (p : Fin (k + 1)) : Fin n :=
    match ((runAt T hn inputs σ s).state p).mode with
    | .inPropose key => key.vproc
    | _ => ⟨0, hn⟩
  let blocked := crashed.image covers
  refine ⟨blocked, (Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans few)), ?_⟩
  intro key avoid
  have settles (p : Fin (k + 1)) :
      ∃ b, ∀ t ≥ b, ¬ IsUnsafeAt (runAt T hn inputs σ t) p key := by
    by_cases hp : p ∈ crashed
    · refine ⟨s, fun t ht hUnsafe => ?_⟩
      have eq := runAt_local_eq_of_absent T hn inputs σ p ht
        (fun u lo _ => stoppedAfter p hp u lo)
      have mode := (isUnsafeAt_iff_mode T hn inputs (runAt_reachable T hn inputs σ t) p key).mp hUnsafe
      rw [eq] at mode
      have cover : covers p = key.vproc := by simp [covers, mode]
      exact avoid (Finset.mem_image.mpr ⟨p, hp, cover⟩)
    · exact runAt_cofinal_eventually_safe T hn inputs σ p key (alive p hp)
  obtain ⟨bound, hbound⟩ := uniform_finset_bound Finset.univ
    (fun p t => ¬ IsUnsafeAt (runAt T hn inputs σ t) p key) (fun p _ => settles p)
  exact ⟨bound, fun t ht p => hbound p (Finset.mem_univ p) t ht⟩

end BoundedFailures


/-- A simulator's local count of virtual steps, including successfully choosing the input. -/
def virtualRank {Local : Type} : VirtState Local → Nat
  | .uninitialized => 0
  | .running _ stepIdx _ => stepIdx + 1

private theorem virtualRank_step {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (c : SimConfig n k Input Local Shared V) (p q : Fin (k + 1)) (j : Fin n) :
    let old := (c.state q).vstate j
    let new := ((simStep T hn c p).state q).vstate j
    new = old ∨ (virtualRank new = virtualRank old + 1 ∧ q = p ∧
      (c.state p).mode = .dispatch ∧ (c.state p).cursor = j) := by
  dsimp only
  by_cases same : q = p
  · subst q
    by_cases current : j = (c.state p).cursor
    all_goals
      cases hm : (c.state p).mode with
      | readyToPublish key val =>
          cases hph : (c.state p).saPhase key <;>
            simp [simStep, snapshotStep, bgSimProgram, simOp, hm, hph, setAt]
      | inPropose key =>
          cases hph : (c.state p).saPhase key <;>
            simp [simStep, snapshotStep, bgSimProgram, simOp, hm, hph, setAt]
      | dispatch =>
          cases hv : (c.state p).vstate (c.state p).cursor with
          | uninitialized =>
              cases hph : (c.state p).saPhase ⟨(c.state p).cursor, 0⟩ with
              | idle =>
                  simp [simStep, snapshotStep, bgSimProgram, simOp, hm, hv, hph, setAt]
              | published _ =>
                  simp [simStep, snapshotStep, bgSimProgram, simOp, hm, hv, hph]
              | snapshotted _ _ =>
                  simp [simStep, snapshotStep, bgSimProgram, simOp, hm, hv, hph]
              | finalized _ =>
                  cases hp : SafeAgreement.probeVal (fun q => (c.memory q).slots ⟨(c.state p).cursor, 0⟩) with
                  | none =>
                      simp [simStep, snapshotStep, bgSimProgram, simOp, hm, hv, hph, hp, setAt]
                  | some value =>
                      cases value <;>
                        simp [simStep, snapshotStep, bgSimProgram, simOp, hm, hv, hph, hp, setAt,
                          current, upd_ne, virtualRank]
          | running vlocal stepIdx wc =>
              cases hop : T.op (c.state p).cursor vlocal with
              | put _ _ =>
                  simp [simStep, snapshotStep, bgSimProgram, simOp, hm, hv, hop, setAt, current, upd_ne, virtualRank]
              | read cont =>
                  cases hph : (c.state p).saPhase ⟨(c.state p).cursor, stepIdx + 1⟩ with
                  | idle =>
                      simp [simStep, snapshotStep, bgSimProgram, simOp, hm, hv, hop, hph, setAt]
                  | published _ =>
                      simp [simStep, snapshotStep, bgSimProgram, simOp, hm, hv, hop, hph]
                  | snapshotted _ _ =>
                      simp [simStep, snapshotStep, bgSimProgram, simOp, hm, hv, hop, hph]
                  | finalized _ =>
                      cases hp : SafeAgreement.probeVal (fun q => (c.memory q).slots ⟨(c.state p).cursor, stepIdx + 1⟩) with
                      | none =>
                          simp [simStep, snapshotStep, bgSimProgram, simOp, hm, hv, hop, hph, hp, setAt]
                      | some value =>
                          cases value <;>
                            simp [simStep, snapshotStep, bgSimProgram, simOp, hm, hv, hop, hph, hp, setAt,
                              current, upd_ne, virtualRank]
              | decide _ _ =>
                  cases he : (c.state p).emittedDecision <;>
                    simp [simStep, snapshotStep, bgSimProgram, simOp, hm, hv, hop, he, setAt,
                      current, upd_ne, virtualRank]
              | noop =>
                  simp [simStep, snapshotStep, bgSimProgram, simOp, hm, hv, hop, setAt]
  · rw [simStep, snapshotStep_state_ne _ _ same]
    exact Or.inl rfl

theorem virtualRank_mono {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) (σ : Schedule (k + 1)) (p : Fin (k + 1)) (j : Fin n) :
    Monotone (fun t => virtualRank ((runAt T hn inputs σ t).state p |>.vstate j)) := by
  apply monotone_nat_of_le_succ
  intro t
  rw [runAt_succ]
  rcases virtualRank_step T hn (runAt T hn inputs σ t) (σ t) p j with unchanged | ⟨increment, _, _, _⟩
  · rw [unchanged]
  · rw [increment]
    omega

private theorem local_virtual_state_constant {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) (σ : Schedule (k + 1)) (p : Fin (k + 1)) (j : Fin n)
    {s : Nat} (constant : ∀ t ≥ s,
      virtualRank ((runAt T hn inputs σ t).state p |>.vstate j) =
        virtualRank ((runAt T hn inputs σ s).state p |>.vstate j)) :
    ∀ t ≥ s, ((runAt T hn inputs σ t).state p).vstate j =
      ((runAt T hn inputs σ s).state p).vstate j := by
  intro t ht
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction d with
  | zero => rfl
  | succ d ih =>
      have prior := ih (Nat.le_add_right _ _)
      have h1 := constant (s+d) (Nat.le_add_right _ _)
      have h2 := constant (s+d+1) (by omega)
      rw [← Nat.add_assoc, runAt_succ]
      rcases virtualRank_step T hn (runAt T hn inputs σ (s+d)) (σ (s+d)) p j with unchanged | ⟨increment, _, _, _⟩
      · exact unchanged.trans prior
      · rw [runAt_succ] at h2
        omega


section PendingOperations

variable {n k : Nat} {Input Local Shared V : Type}
variable (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
variable (inputs : Fin (k + 1) → Input) (σ : Schedule (k + 1))

/-- Finish the two unsafe substeps of a physical proposal, preserving its cursor. -/
private theorem runAt_inPropose_finishes (p : Fin (k + 1)) (cofinal : Cofinal σ p)
    (t : Nat) (key : InstanceKey n)
    (mode : ((runAt T hn inputs σ t).state p).mode = .inPropose key) :
    ∃ u ≥ t, ((runAt T hn inputs σ u).state p).mode = .dispatch ∧
      ((runAt T hn inputs σ u).state p).cursor = ((runAt T hn inputs σ t).state p).cursor ∧
      ∃ val, ((runAt T hn inputs σ u).state p).saPhase key = .finalized val := by
  have reach := runAt_reachable T hn inputs σ t
  have hu := (isUnsafeAt_iff_mode T hn inputs reach p key).mpr mode
  rcases (inPropose_cases T hn inputs reach hu).2 with ⟨val, pub⟩ | ⟨val, saw, snap⟩
  · obtain ⟨u, hu, act, eq⟩ := runAt_next_own T hn inputs σ p cofinal t
    have step := inPropose_published_step T hn (p := p) (c := runAt T hn inputs σ u)
      (by rwa [eq]) (by rwa [eq] : ((runAt T hn inputs σ u).state p).saPhase key = .published val)
    obtain ⟨w, hw, act', eq'⟩ := runAt_next_own T hn inputs σ p cofinal (u+1)
    have hm : ((runAt T hn inputs σ w).state p).mode = .inPropose key := by
      rw [eq', runAt_succ, act]
      exact step.1
    have hs : ((runAt T hn inputs σ w).state p).saPhase key =
        .snapshotted val (SafeAgreement.anyCommitted (projectInstance (runAt T hn inputs σ u) key).slots) := by
      rw [eq', runAt_succ, act]
      exact step.2.1
    have last := inPropose_snapshotted_step T hn hm hs
    refine ⟨w+1, by omega, ?_, ?_, val, ?_⟩
    · rw [runAt_succ, act']
      exact last.1
    · rw [runAt_succ, act', last.2.2.2, eq', runAt_succ, act, step.2.2, eq]
    · rw [runAt_succ, act']
      exact last.2.1
  · obtain ⟨u, hu, act, eq⟩ := runAt_next_own T hn inputs σ p cofinal t
    have last := inPropose_snapshotted_step T hn (p := p) (c := runAt T hn inputs σ u)
      (by rwa [eq]) (by rwa [eq] : ((runAt T hn inputs σ u).state p).saPhase key = .snapshotted val saw)
    refine ⟨u+1, by omega, ?_, ?_, val, ?_⟩
    · rw [runAt_succ, act]
      exact last.1
    · rw [runAt_succ, act, last.2.2.2, eq]
    · rw [runAt_succ, act]
      exact last.2.1

/-- Once a visiting simulator proposes for its current input or read instance,
it reaches the corresponding polling state after finitely many of its own steps. -/
private theorem runAt_polling_state (p : Fin (k + 1)) (cofinal : Cofinal σ p)
    (t : Nat) (key : InstanceKey n)
    (mode : ((runAt T hn inputs σ t).state p).mode = .dispatch)
    (pending : pendingKey T ((runAt T hn inputs σ t).state p) = some key) :
    ∃ u ≥ t, ((runAt T hn inputs σ u).state p).mode = .dispatch ∧
      ((runAt T hn inputs σ u).state p).cursor = ((runAt T hn inputs σ t).state p).cursor ∧
      ∃ val, ((runAt T hn inputs σ u).state p).saPhase key = .finalized val := by
  have quiet := modeInvariant_reachable T hn inputs (runAt_reachable T hn inputs σ t) p
  simp only [ModeInvariantAt, mode] at quiet
  cases hph : ((runAt T hn inputs σ t).state p).saPhase key with
  | published _ => simpa [hph, SafeAgreement.LocalPhase.isUnsafePhase] using quiet key
  | snapshotted _ _ => simpa [hph, SafeAgreement.LocalPhase.isUnsafePhase] using quiet key
  | finalized val => exact ⟨t, le_rfl, mode, rfl, val, hph⟩
  | idle =>
      obtain ⟨u, hu, act, eql⟩ := runAt_next_own T hn inputs σ p cofinal t
      let c := runAt T hn inputs σ u
      have md : (c.state p).mode = .dispatch := by rwa [show c.state p = _ from eql]
      have pk : pendingKey T (c.state p) = some key := by rwa [show c.state p = _ from eql]
      have ph : (c.state p).saPhase key = .idle := by rwa [show c.state p = _ from eql]
      have launched :
          (((simStep T hn c p).state p).mode = .inPropose key ∨
           ∃ val, ((simStep T hn c p).state p).mode = .readyToPublish key val) ∧
          ((simStep T hn c p).state p).cursor = (c.state p).cursor := by
        cases hv : (c.state p).vstate (c.state p).cursor with
        | uninitialized =>
            simp [pendingKey, hv] at pk
            subst key
            simp [simStep, snapshotStep, bgSimProgram, simOp, setAt, md, hv, ph]
        | running vlocal stepIdx wc =>
            cases hop : T.op (c.state p).cursor vlocal <;> simp [pendingKey, hv, hop] at pk
            subst key
            simp [simStep, snapshotStep, bgSimProgram, simOp, setAt, md, hv, hop, ph]
      have cursorEq : ((runAt T hn inputs σ (u+1)).state p).cursor =
          ((runAt T hn inputs σ t).state p).cursor := by
        rw [runAt_succ, act]
        exact launched.2.trans (congrArg SimLocal.cursor eql)
      have launched' : ((runAt T hn inputs σ (u+1)).state p).mode = .inPropose key ∨
          ∃ val, ((runAt T hn inputs σ (u+1)).state p).mode = .readyToPublish key val := by
        rw [runAt_succ, act]
        exact launched.1
      rcases launched' with proposal | ⟨val, ready⟩
      · obtain ⟨w, hw, hmode, hcur, final⟩ :=
          runAt_inPropose_finishes T hn inputs σ p cofinal (u+1) key proposal
        exact ⟨w, by omega, hmode, hcur.trans cursorEq, final⟩
      · obtain ⟨v, hv, act', eq'⟩ := runAt_next_own T hn inputs σ p cofinal (u+1)
        have step := readyToPublish_step T hn inputs (runAt_reachable T hn inputs σ v)
          (p := p) (key := key) (val := val) (by rwa [eq'])
        obtain ⟨w, hw, hmode, hcur, final⟩ :=
          runAt_inPropose_finishes T hn inputs σ p cofinal (v+1) key
            (by rw [runAt_succ, act']; exact step.1)
        refine ⟨w, by omega, hmode, ?_, final⟩
        rw [hcur, runAt_succ, act', step.2.2.2, eq', cursorEq]

/-- The poll response is available when a proposal has finalized and every slot for
that instance is free of unsafe proposals. The response has the required tag. -/
private theorem runAt_poll_value (p : Fin (k + 1)) (t : Nat) (key : InstanceKey n)
    (final : ∃ val, ((runAt T hn inputs σ t).state p).saPhase key = .finalized val)
    (safe : ∀ q, ¬ IsUnsafeAt (runAt T hn inputs σ t) q key) :
    ∃ q val, SafeAgreement.probeVal (projectInstance (runAt T hn inputs σ t) key).slots = some val ∧
      ValidPayloadFor inputs q key val := by
  let c := runAt T hn inputs σ t
  have reach := runAt_reachable T hn inputs σ t
  have wf := projectInstance_wellFormed T hn inputs reach key
  have done : ∃ q, ((projectInstance c key).locals q).isFinalized = true := by
    obtain ⟨val, ph⟩ := final
    exact ⟨p, by change ((c.state p).saPhase key).isFinalized = true; rw [ph]; rfl⟩
  have allSafe (q : Fin (k + 1)) : ((projectInstance c key).slots q).isUnsafe = false := by
    have no := safe q
    apply Bool.eq_false_iff.mpr
    exact fun h => no (Or.inr h)
  obtain ⟨q, val, probe⟩ := wf.readiness done allSafe
  have slot := ((SafeAgreement.probe_eq_some_iff _ _ _).mp probe).2.1
  have tag := slot_payload_valid T hn inputs reach (p := q) (key := key) (val := val)
    (by change ((projectInstance c key).slots q).val? = _; rw [slot]; rfl)
  exact ⟨q, val, (SafeAgreement.probeVal_eq_some_iff _ _).mpr ⟨q, probe⟩, tag⟩

end PendingOperations


section UnboundedProgress

variable {n k : Nat} {Input Local Shared V : Type}
variable (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
variable (inputs : Fin (k + 1) → Input) (σ : Schedule (k + 1))

private theorem runAt_pending_changes_state (p : Fin (k + 1)) (cofinal : Cofinal σ p)
    (t : Nat) (key : InstanceKey n)
    (cursor : ((runAt T hn inputs σ t).state p).cursor = key.vproc)
    (mode : ((runAt T hn inputs σ t).state p).mode = .dispatch)
    (pending : pendingKey T ((runAt T hn inputs σ t).state p) = some key)
    (safe : ∀ u ≥ t, ∀ q, ¬ IsUnsafeAt (runAt T hn inputs σ u) q key)
    (constant : ∀ u ≥ t, ((runAt T hn inputs σ u).state p).vstate key.vproc =
      ((runAt T hn inputs σ t).state p).vstate key.vproc) : False := by
  obtain ⟨u, hu, hm, hc, fin⟩ := runAt_polling_state T hn inputs σ p cofinal t key mode pending
  obtain ⟨v, hv, act, eq⟩ := runAt_next_own T hn inputs σ p cofinal u
  let c := runAt T hn inputs σ v
  have lo := hu.trans hv
  have md : (c.state p).mode = .dispatch := by rwa [show c.state p = _ from eq]
  have cur : (c.state p).cursor = key.vproc := by rwa [show c.state p = _ from eq, hc]
  have final : ∃ val, (c.state p).saPhase key = .finalized val := by
    rwa [show c.state p = _ from eq]
  obtain ⟨q, val, probe, tag⟩ := runAt_poll_value T hn inputs σ p v key final (safe v lo)
  have still : pendingKey T (c.state p) = some key := by
    unfold pendingKey at pending ⊢
    rwa [cur, constant v lo, ← cursor]
  have frozen : ((simStep T hn c p).state p).vstate key.vproc = (c.state p).vstate key.vproc := by
    have h := (constant (v+1) (lo.trans (Nat.le_succ v))).trans (constant v lo).symm
    rwa [runAt_succ, act] at h
  have cfg : c = runAt T hn inputs σ v := rfl
  change SafeAgreement.probeVal (projectInstance c key).slots = some val at probe
  cases hvstate : (c.state p).vstate (c.state p).cursor with
  | uninitialized =>
      simp only [pendingKey, hvstate, Option.some.injEq] at still
      subst key
      obtain ⟨chosen, ph⟩ := final
      change val = .inputVal (inputs q) at tag
      subst val
      have next := (poll_some_advances_init T hn md hvstate ph probe).2.2
      rw [next, hvstate] at frozen
      cases frozen
  | running vlocal stepIdx wc =>
      cases hop : T.op (c.state p).cursor vlocal <;> simp [pendingKey, hvstate, hop] at still
      subst key
      obtain ⟨chosen, ph⟩ := final
      change ∃ snap, val = .scanVal snap at tag
      obtain ⟨snap, rfl⟩ := tag
      have next := (poll_some_advances_read T hn md hvstate hop ph probe).2.2
      rw [next, hvstate] at frozen
      have count := congrArg virtualRank frozen
      simp [virtualRank] at count

private theorem nat_rank_freezes {f : Nat → Nat} (mono : Monotone f)
    (bounded : ∃ b, ∀ t, f t ≤ b) :
    ∃ s, ∀ t ≥ s, f t = f s := by
  classical
  let b := Nat.find bounded
  have upper : ∀ t, f t ≤ b := Nat.find_spec bounded
  have attain : ∃ t, f t = b := by
    by_cases zero : b = 0
    · exact ⟨0, Nat.le_antisymm (upper 0) (by omega)⟩
    · by_contra missing
      push Not at missing
      have smaller : ∀ t, f t ≤ b - 1 := fun t => by
        have := upper t
        have := missing t
        omega
      have contradiction := Nat.find_min' bounded smaller
      omega
  obtain ⟨s, hs⟩ := attain
  exact ⟨s, fun t ht => Nat.le_antisymm (hs ▸ upper t) (mono ht)⟩

/-- Every cofinal simulator executes arbitrarily many operations of every virtual
actor whose individual agreements eventually stay free of unsafe proposals. -/
theorem runAt_virtualRank_unbounded (p : Fin (k + 1)) (cofinal : Cofinal σ p) (j : Fin n)
    (noNoop : ∀ j st, T.op j st ≠ .noop)
    (unblocked : ∀ key : InstanceKey n, key.vproc = j →
      ∃ b, ∀ t ≥ b, ∀ q, ¬ IsUnsafeAt (runAt T hn inputs σ t) q key) :
    ∀ rank : Nat, ∃ t, rank ≤ virtualRank ((runAt T hn inputs σ t).state p |>.vstate j) := by
  by_contra bounded
  push Not at bounded
  obtain ⟨s, constantRank⟩ := nat_rank_freezes (virtualRank_mono T hn inputs σ p j)
    (by obtain ⟨b, h⟩ := bounded; exact ⟨b, fun t => Nat.le_of_lt (h t)⟩)
  have constant := local_virtual_state_constant T hn inputs σ p j constantRank
  let virtual := ((runAt T hn inputs σ s).state p).vstate j
  have prevents_change (key : InstanceKey n) (hkey : key.vproc = j)
      (operation : ∀ t ≥ s, ((runAt T hn inputs σ t).state p).cursor = j →
        pendingKey T ((runAt T hn inputs σ t).state p) = some key) : False := by
    obtain ⟨b, safe⟩ := unblocked key hkey
    obtain ⟨t, lo, hc, md⟩ := runAt_cofinal_visits T hn inputs σ p cofinal j (max s b)
    have hs := (Nat.le_max_left s b).trans lo
    have hb := (Nat.le_max_right s b).trans lo
    refine runAt_pending_changes_state T hn inputs σ p cofinal t key (hc.trans hkey.symm)
      md (operation t hs hc) (fun u hu => safe u (hb.trans hu)) ?_
    intro u hu
    rw [hkey, constant u (hs.trans hu), constant t hs]
  have executes_write_or_decision (vlocal : Local) (idx wc : Nat)
      (state : virtual = .running vlocal idx wc)
      (operation : (∃ val next, T.op j vlocal = .put val next) ∨
        ∃ val next, T.op j vlocal = .decide val next) : False := by
    obtain ⟨t, lo, hc, md⟩ := runAt_cofinal_visits T hn inputs σ p cofinal j s
    obtain ⟨u, hi, act, eq⟩ := runAt_next_own T hn inputs σ p cofinal t
    let c := runAt T hn inputs σ u
    have hm : (c.state p).mode = .dispatch := by rwa [show c.state p = _ from eq]
    have cursor : (c.state p).cursor = j := by rwa [show c.state p = _ from eq]
    have localState : (c.state p).vstate j = .running vlocal idx wc :=
      (constant u (lo.trans hi)).trans state
    have frozen := constant (u+1) (by omega)
    rw [runAt_succ, act] at frozen
    change ((simStep T hn c p).state p).vstate j = virtual at frozen
    rw [state] at frozen
    rcases operation with ⟨val, next, hop⟩ | ⟨val, next, hop⟩
    · simp [simStep, snapshotStep, bgSimProgram, simOp, hm, cursor, localState, hop, setAt] at frozen
    · cases he : (c.state p).emittedDecision <;>
        simp [simStep, snapshotStep, bgSimProgram, simOp, hm, cursor, localState, hop, he, setAt] at frozen
  cases state : virtual with
  | uninitialized =>
      apply prevents_change (⟨j, 0⟩ : InstanceKey n) rfl
      intro t ht hc
      have hv := (constant t ht).trans state
      simp [pendingKey, hc, hv]
  | running vlocal idx wc =>
      cases hop : T.op j vlocal with
      | noop => exact noNoop j vlocal hop
      | put val next => exact executes_write_or_decision vlocal idx wc state (Or.inl ⟨val,next,hop⟩)
      | decide val next => exact executes_write_or_decision vlocal idx wc state (Or.inr ⟨val,next,hop⟩)
      | read cont =>
          apply prevents_change (⟨j, idx+1⟩ : InstanceKey n) rfl
          intro t ht hc
          have hv := (constant t ht).trans state
          simp [pendingKey, hc, hv, hop]

end UnboundedProgress


section DecisionTransfer

variable {n k : Nat} {Input Local Shared V : Type}
variable (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
variable (inputs : Fin (k + 1) → Input) (σ : Schedule (k + 1))

theorem runAt_virtReplay_mono (j : Fin n) (idx : Nat) (localState : Local) (writes : Nat)
    {s t : Nat} (earlier : s ≤ t) (replay : VirtReplay T (runAt T hn inputs σ s) j idx localState writes) :
    VirtReplay T (runAt T hn inputs σ t) j idx localState writes := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le earlier
  induction d with
  | zero => exact replay
  | succ d ih =>
      rw [← Nat.add_assoc, runAt_succ, ← simRun_singleton]
      exact (ih (Nat.le_add_right _ _)).mono T hn
        (ownRowInvariant_reachable T hn inputs (runAt_reachable T hn inputs σ (s+d))) [σ (s+d)]

/-- A simulator executing arbitrarily many operations of a virtual actor
physically emits a decision once that actor has a decision in the virtual replay. -/
theorem runAt_decision_from_virtual (p : Fin (k + 1)) (j : Fin n)
    (unbounded : ∀ rank, ∃ t, rank ≤ virtualRank ((runAt T hn inputs σ t).state p |>.vstate j))
    {s idx wc : Nat} {st next : Local} {value : V}
    (replay : VirtReplay T (runAt T hn inputs σ s) j idx st wc)
    (op : T.op j st = .decide value next) :
    ∃ t v, EmittedDecision.mk p v ∈ (runAt T hn inputs σ t).decisions := by
  classical
  let goal (t : Nat) := idx + 2 ≤ virtualRank ((runAt T hn inputs σ t).state p |>.vstate j)
  have existsStep : ∃ t, goal t := unbounded (idx+2)
  let first := Nat.find existsStep
  have found : goal first := Nat.find_spec existsStep
  have first_pos : 0 < first := by
    by_contra h
    have zero : first = 0 := by omega
    rw [zero] at found
    change idx + 2 ≤ 0 at found
    omega
  let t := first - 1
  have nextTime : t+1 = first := by omega
  have hf : ¬ goal t := Nat.find_min existsStep (by omega : t < first)
  have step := virtualRank_step T hn (runAt T hn inputs σ t) (σ t) p j
  let c := runAt T hn inputs σ t
  have reach := runAt_reachable T hn inputs σ t
  change idx + 2 ≤ virtualRank (((runAt T hn inputs σ first).state p).vstate j) at found
  rw [← nextTime, runAt_succ] at found
  change idx + 2 ≤ virtualRank (((simStep T hn c (σ t)).state p).vstate j) at found
  rcases step with same | ⟨increment, actor, mode, cursor⟩
  · exfalso
    apply hf
    rwa [same] at found
  · rw [increment] at found
    have exactly : virtualRank ((c.state p).vstate j) = idx + 1 := by
      change ¬ idx+2 ≤ virtualRank ((c.state p).vstate j) at hf
      change idx+2 ≤ virtualRank ((c.state p).vstate j) + 1 at found
      omega
    rw [← actor] at mode cursor
    change (c.state p).mode = .dispatch at mode
    change (c.state p).cursor = j at cursor
    cases hstate : (c.state p).vstate j with
    | uninitialized => simp [hstate, virtualRank] at exactly
    | running localState count writes =>
        have hcount : count = idx := by simpa [hstate, virtualRank] using exactly
        subst count
        have haveReplay := virtReplayInvariant_reachable T hn inputs reach p j localState idx writes hstate
        have r1 := runAt_virtReplay_mono T hn inputs σ j idx st wc (Nat.le_max_right t s) replay
        have r2 := runAt_virtReplay_mono T hn inputs σ j idx localState writes (Nat.le_max_left t s) haveReplay
        obtain ⟨stateEq, _⟩ := VirtReplay.unique r2 r1
        subst localState
        cases emitted : (c.state p).emittedDecision with
        | false =>
            refine ⟨t+1, value, ?_⟩
            rw [runAt_succ, ← actor]
            change EmittedDecision.mk p value ∈ (simStep T hn c p).decisions
            simp [simStep, snapshotStep, bgSimProgram, simOp, mode, cursor, hstate, op, emitted]
        | true =>
            have cnt := decisionInvariant_reachable T hn inputs reach p
            change decisionCount c.decisions p = _ at cnt
            rw [emitted] at cnt
            cases hd : c.decisions.filter (fun d => decide (d.actor = p)) with
            | nil => simp [decisionCount, hd] at cnt
            | cons d rest =>
                have mem : d ∈ c.decisions.filter (fun d => decide (d.actor = p)) := by
                  rw [hd]; exact List.mem_cons_self
                obtain ⟨present, owner⟩ := List.mem_filter.mp mem
                have ownerEq : d.actor = p := of_decide_eq_true owner
                refine ⟨t, d.value, ?_⟩
                change EmittedDecision.mk p d.value ∈ c.decisions
                cases d
                simp_all

end DecisionTransfer

end DistributedAlgorithms.SharedMemory.BGSnapshotSimulation
