import DistributedAlgorithms.IOA.TimeToDecide

/-! Controls for §8.6. The finite example charges disablement at the closing
event. The two-process execution attains the three-phase bound and continues
forever, with both sends, both deliveries and both decisions in every round. -/
open DistributedAlgorithms.IOA
open scoped NNReal ENNReal

namespace IOATaskDeadlineChecks

def one : Duration := ⟨1, zero_lt_one⟩

namespace TwoProcess

open DecisionNetwork

private abbrev S := State Bool Bool
private abbrev Act := Action Bool Bool Bool
private def ab : Channel Bool := ⟨(false,true), Bool.false_ne_true⟩
private def ba : Channel Bool := ⟨(true,false), Ne.symm Bool.false_ne_true⟩
private def result (x : Bool → Bool) := x false != x true

/-- Prefix through the first deliveries and repeat sends, followed by a
six-event cycle. Each row describes the state immediately before its event. -/
private inductive Phase
  | initA | initB | firstSendA | firstSendB | firstPopA | firstPopB | refillA | refillB
  | decideA | decideB | popA | popB | sendA | sendB
  deriving DecidableEq

private def next : Phase → Phase
  | .initA => .initB
  | .initB => .firstSendA
  | .firstSendA => .firstSendB
  | .firstSendB => .firstPopA
  | .firstPopA => .firstPopB
  | .firstPopB => .refillA
  | .refillA => .refillB
  | .refillB => .decideA
  | .decideA => .decideB
  | .decideB => .popA
  | .popA => .popB
  | .popB => .sendA
  | .sendA => .sendB
  | .sendB => .decideA

private def label : Phase → Act
  | .initA => .init false false
  | .initB => .init true true
  | .firstSendA | .refillA | .sendA => .send ab false
  | .firstSendB | .refillB | .sendB => .send ba true
  | .firstPopA | .popA => .deliver ab false
  | .firstPopB | .popB => .deliver ba true
  | .decideA => .decide false true
  | .decideB => .decide true true

private def snapshot (ownA ownB gotA gotB queuedA queuedB : Bool) : S where
  entry pair :=
    let known := match pair with
      | (false,false) => ownA
      | (true,true) => ownB
      | (true,false) => gotA
      | (false,true) => gotB
    if known then some pair.2 else none
  queue e := if (if e.val.1 then queuedB else queuedA) then [e.val.1] else []

private def before : Phase → S
  | .initA => empty Bool Bool
  | .initB => snapshot true false false false false false
  | .firstSendA => snapshot true true false false false false
  | .firstSendB => snapshot true true false false true false
  | .firstPopA => snapshot true true false false true true
  | .firstPopB => snapshot true true true false false true
  | .refillA | .sendA => snapshot true true true true false false
  | .refillB | .sendB => snapshot true true true true true false
  | .decideA | .decideB | .popA => snapshot true true true true true true
  | .popB => snapshot true true true true false true

private theorem channels (e : Channel Bool) : e = ab ∨ e = ba := by
  obtain ⟨⟨i,j⟩, ne⟩ := e
  cases i <;> cases j
  · exact (ne rfl).elim
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact (ne rfl).elim

private theorem state_eq {s t : S}
    (entries : ∀ i j, s.entry (i,j) = t.entry (i,j))
    (queues : ∀ e, s.queue e = t.queue e) : s = t := by
  have he : s.entry = t.entry := funext fun ⟨i,j⟩ => entries i j
  have hq := funext queues
  cases s; cases t; congr

private theorem step_to {s t u : S} {a : Act} (st : Step result s a t) (eq : t = u) :
    Step result s a u := eq ▸ st

private theorem legal_step (p : Phase) : Step result (before p) (label p) (before (next p)) := by
  cases p
  case' initA => apply step_to (.init false false)
  case' initB => apply step_to (.init true true)
  case' firstSendA => apply step_to (.send ab false rfl)
  case' firstSendB => apply step_to (.send ba true rfl)
  case' firstPopA => apply step_to (.deliver ab false [] rfl)
  case' firstPopB => apply step_to (.deliver ba true [] rfl)
  case' refillA => apply step_to (.send ab false rfl)
  case' refillB => apply step_to (.send ba true rfl)
  case' decideA => exact .decide false id (fun j => by cases j <;> rfl)
  case' decideB => exact .decide true id (fun j => by cases j <;> rfl)
  case' popA => apply step_to (.deliver ab false [] rfl)
  case' popB => apply step_to (.deliver ba true [] rfl)
  case' sendA => apply step_to (.send ab false rfl)
  case' sendB => apply step_to (.send ba true rfl)
  all_goals
    apply state_eq
    · intro i j; cases i <;> cases j <;> rfl
    · intro e; rcases channels e with rfl | rfl <;> rfl

private def advance (p : Phase) : ℕ → Phase
  | 0 => p
  | n+1 => advance (next p) n

private theorem advance_add (p : Phase) (n k : ℕ) :
    advance p (n+k) = advance (advance p n) k := by
  induction n generalizing p with
  | zero => simp [advance]
  | succ n ih => rw [Nat.succ_add]; exact ih (next p)

private abbrev phase := advance .initA

private theorem phase_succ (n : ℕ) : phase (n+1) = next (phase n) := advance_add _ n 1

def path : Path S Act :=
  ⟨before .initA, Word.ofStream fun n => (label (phase n), before (next (phase n)))⟩

private theorem boundary (n : ℕ) : path.stateAt n = before (phase n) := by
  cases n with
  | zero => rfl
  | succ n => rw [phase_succ]; rfl

private theorem occurrence {c : (tasks result).Task} {n : ℕ}
    (h : owner (label (phase n)) = some c) : path.TaskOccurs (tasks result) c n :=
  ⟨_, _, rfl, h⟩

/-- Every task occurs in the next fourteen slots from each row, including
the transient prefix. This finite check only inspects labels on the cycle. -/
private theorem visit (p : Phase) (c : DecisionNetwork.Task Bool) :
    ∃ k : Fin 14, owner (label (advance p k)) = some c := by
  rcases c with e | e | i
  · rcases channels e with rfl | rfl <;> cases p <;> decide
  · rcases channels e with rfl | rfl <;> cases p <;> decide
  · cases i <;> cases p <;> decide

theorem fairRun : path.IsFairExecution (tasks result) := by
  refine ⟨⟨rfl, ?_⟩, ?_⟩
  · intro n a s he
    change some (_,_) = some (a,s) at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj he)
    rw [boundary]
    exact legal_step _
  · intro c
    left
    intro n
    obtain ⟨k,h⟩ := visit (phase n) c
    exact ⟨n+k, Nat.le_add_right .., occurrence (by rwa [phase, advance_add])⟩

/-- The first sends cost one, the first deliveries cost one, then the first
decision of each round advances time by one. Other events share a timestamp. -/
private def bump : Phase → ℕ
  | .firstSendA | .firstPopA | .decideA => 1
  | _ => 0

private def cost (p : Phase) : ℕ → ℕ
  | 0 => 0
  | n+1 => bump p + cost (next p) n

private theorem cost_add (p : Phase) (n k : ℕ) :
    cost p (n+k) = cost p n + cost (advance p n) k := by
  induction n generalizing p with
  | zero => simp [cost, advance]
  | succ n ih =>
    rw [Nat.succ_add]
    simp only [cost, advance, ih, Nat.add_assoc]

def time (n : ℕ) : ℝ≥0 := cost .initA n

private theorem time_mono : Monotone time := by
  apply monotone_nat_of_le_succ
  intro n
  exact Nat.cast_le.mpr ((Nat.le_add_right ..).trans_eq (cost_add .initA n 1).symm)

private def eligible (s : S) : DecisionNetwork.Task Bool → Bool
  | .inl e => (s.entry (e.val.1,e.val.1)).isSome
  | .inr (.inl e) => !(s.queue e).isEmpty
  | .inr (.inr i) => (s.entry (i,false)).isSome && (s.entry (i,true)).isSome

private theorem eligible_of_enabled {s : S} {c} (h : (tasks result).Enabled c s) :
    eligible s c = true := by
  obtain ⟨a,t,mem,st⟩ := h
  change owner a = some c at mem
  change Step result s a t at st
  cases st with
  | init => contradiction
  | send e v own => cases mem; simp [eligible, own]
  | deliver e v tail head => cases mem; simp [eligible, head]
  | decide i x full => cases mem; simp [eligible, full]

/-- Check the inclusive cost through the selected occurrence. Each row
checks every enabled directed send, delivery and decision, including repeats. -/
private theorem visit_in_time (p : Phase) (c : DecisionNetwork.Task Bool) :
    eligible (before p) c = true → ∃ k : Fin 14,
      owner (label (advance p k)) = some c ∧ cost p (k.val+1) ≤ 1 := by
  rcases c with e | e | i
  · rcases channels e with rfl | rfl <;> cases p <;> decide
  · rcases channels e with rfl | rfl <;> cases p <;> decide
  · cases i <;> cases p <;> decide

private theorem grows (p : Phase) (k : ℕ) : k ≤ cost p (k*6) := by
  have six (s : Phase) : 1 ≤ cost s 6 := by cases s <;> decide
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [Nat.succ_mul, cost_add]
    exact Nat.add_le_add ih (six _)

theorem admissible : path.Admissible (tasks result) (bounds one one) time := by
  refine ⟨by simp [time, cost], time_mono, ?_, ?_⟩
  · intro _ b
    obtain ⟨k,hk⟩ := exists_nat_ge b
    exact ⟨k*6, hk.trans ((Nat.cast_le.mpr (grows .initA k)).trans (time_mono (Nat.le_succ _)))⟩
  · intro c n b hb on
    have bound : bounds one one c = some one := by rcases c with e | e | i <;> rfl
    obtain rfl := Option.some.inj (hb.symm.trans bound)
    rw [boundary] at on
    obtain ⟨k,member,due⟩ := visit_in_time (phase n) c (eligible_of_enabled on)
    refine ⟨n+k, Nat.le_add_right .., ⟨_, _, rfl, Or.inl ?_⟩, ?_⟩
    · change owner (label (advance .initA (n+k))) = some c
      rwa [advance_add]
    · change (cost .initA (n+k+1) : ℝ≥0) ≤ (cost .initA n : ℝ≥0) + 1
      rw [Nat.add_assoc, cost_add, Nat.cast_add]
      exact add_le_add_right (by exact_mod_cast due) _

/-- Fairness permits this infinite sequence of labels. A clock that stays at
zero violates divergence even when every deadline is removed. -/
theorem frozenClockForbidden : ¬ path.Admissible (tasks result) (fun _ => none) (fun _ => 0) := by
  intro clock
  obtain ⟨_, h⟩ := clock.diverges (fun _ => rfl) 1
  exact (not_le_of_gt zero_lt_one) h

private theorem at_iff {p : Act → Prop} {n} : path.EventAt p n ↔ p (label (phase n)) := by
  constructor
  · rintro ⟨a,s,he,h⟩
    change some (_,_) = some (a,s) at he
    cases he
    exact h
  · intro h
    exact ⟨_, _, rfl, h⟩

theorem inputs : AllInitialized path := by
  intro i
  cases i
  · exact ⟨0, at_iff.mpr rfl⟩
  · exact ⟨1, at_iff.mpr rfl⟩

private theorem first_position {p : Act → Prop} (seen : ∃ n, path.EventAt p n) (k : ℕ)
    (atK : p (label (phase k))) (earlier : ∀ j : Fin k, ¬ p (label (phase j))) :
    (Path.firstOccurrence seen).val = k := by
  apply le_antisymm (Path.firstOccurrence_le seen (at_iff.mpr atK))
  exact le_of_not_gt fun lt => earlier ⟨_, lt⟩ (at_iff.mp (Path.firstOccurrence_spec seen))

private theorem latest_bool (e : Bool → path.EventOccurrence) (a b : ℕ)
    (ha : (e false).val = a) (hb : (e true).val = b) (le : a ≤ b) :
    (Path.latestOccurrence e).val = b := by
  obtain ⟨⟨i,hi⟩, largest⟩ := Path.latestOccurrence_spec e
  apply le_antisymm _ (hb ▸ largest true)
  rw [hi]
  cases i
  · exact ha ▸ le
  · exact hb.le

theorem firstPositions :
    (lastFirstInit inputs).val = 1 ∧ (lastFirstDecision (allDecided fairRun inputs)).val = 9 := by
  constructor
  · apply latest_bool _ 0 1 _ _ (Nat.zero_le _)
    · exact first_position _ 0 rfl (fun j => j.elim0)
    · apply first_position (inputs true) 1 rfl
      simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
      exact Bool.false_ne_true
  · apply latest_bool _ 8 9 _ _ (Nat.le_succ _)
    · apply first_position (allDecided fairRun inputs false) 8 rfl
      unfold IsDecision
      decide
    · apply first_position (allDecided fairRun inputs true) 9 rfl
      unfold IsDecision
      decide

/-- First inits at time zero, sends at one, deliveries at two and first
decisions at three. The admissible clock realizes the worst-time bound. -/
theorem threePhases :
    time 1 = 0 ∧ time 2 = 0 ∧ time 3 = 1 ∧ time 4 = 1 ∧ time 5 = 2 ∧ time 6 = 2 ∧
    time 9 = 3 ∧ time 10 = 3 ∧
    Path.timeBetween fairRun (bounds one one) (clock_nonempty fairRun one one)
      (lastFirstInit inputs) (lastFirstDecision (allDecided fairRun inputs)) = 3 := by
  refine ⟨Nat.cast_zero, Nat.cast_zero, Nat.cast_one, Nat.cast_one, rfl, rfl, rfl, rfl, ?_⟩
  apply le_antisymm
  · convert timeToDecide_le fairRun inputs one one using 1
    norm_num [one]
  · let T : Path.Clock fairRun (bounds one one) := ⟨time, admissible⟩
    apply le_iSup_of_le T
    change 3 ≤ ((time ((lastFirstDecision _).val+1) - time ((lastFirstInit _).val+1) : ℝ≥0) : ℝ≥0∞)
    rw [firstPositions.1, firstPositions.2]
    have origin : time 2 = 0 := Nat.cast_zero
    have finish : time 10 = 3 := rfl
    rw [finish, origin, tsub_zero]
    rfl

/-- Changing the input between two sends queues two different values. The
first delivery writes the old head and leaves the new value at the head. -/
theorem repeatedInputsFIFO :
    let s := (empty Bool Bool).write (false,false) false
    let q := s.enqueue ab false
    let u := q.write (false,false) true
    let v := u.enqueue ab true
    let w := v.receive ab false [true]
    Step result (empty Bool Bool) (.init false false) s ∧
    Step result s (.send ab false) q ∧ Step result q (.init false true) u ∧
    Step result u (.send ab true) v ∧ v.queue ab = [false,true] ∧
    Step result v (.deliver ab false) w ∧ w.entry (true,false) = some false ∧
    w.queue ab = [true] ∧ Step result w (.deliver ab true) (w.receive ab true []) ∧
    (w.receive ab true []).entry (true,false) = some true ∧ ¬ ∃ t, Step result v (.deliver ab true) t := by
  refine ⟨.init .., .send _ _ rfl, .init .., .send _ _ rfl, rfl, .deliver _ _ _ rfl, rfl, rfl,
    .deliver _ _ _ rfl, rfl, ?_⟩
  rintro ⟨t,st⟩
  cases st with
  | deliver _ _ tail head =>
    change [false,true] = true :: tail at head
    cases head

end TwoProcess

/-- In a singleton network there are no directed channels. Its sole init
immediately supplies the complete vector for a decision. -/
theorem singletonReady (v : Bool) :
    IsEmpty (DecisionNetwork.Channel Unit) ∧
    let s := (DecisionNetwork.empty Unit Bool).write ((),()) v
    DecisionNetwork.Step (fun x => x ()) (DecisionNetwork.empty Unit Bool) (.init () v) s ∧
    DecisionNetwork.Step (fun x => x ()) s (.decide () v) s := by
  refine ⟨⟨fun e => e.property (Subsingleton.elim ..)⟩, .init .., ?_⟩
  exact DecisionNetwork.Step.decide () (fun _ => v) (fun j => by cases j; rfl)

namespace Disablement

inductive Action
  | mark | cancel | fire
  deriving DecidableEq

private def step (s : Bool) : Action → Bool → Prop
  | .mark, t => t = s
  | .cancel, t => t = false
  | .fire, t => s = true ∧ t = false

private def system : Automaton Bool Action where
  initial s := s = true
  initialized := ⟨_, rfl⟩
  role
    | .fire => .output
    | _ => .input
  step := step
  step_labeled := by intro s a t _; cases a <;> intro h <;> cases h
  input_enabled := by
    intro s a h
    cases a with
    | mark | cancel => exact ⟨_, rfl⟩
    | fire => contradiction

private def tasks : TaskPartition system where
  Task := Unit
  member _ a := a = .fire
  nonempty _ := ⟨_, rfl⟩
  covers a := by cases a <;> simp [LocallyControlled, system]
  disjoint := fun _ _ => Subsingleton.elim ..

def path := Path.ofList true [(Action.mark,true), (.cancel,false)]

private theorem enabled (s : Bool) : tasks.Enabled () s ↔ s = true := by
  constructor
  · rintro ⟨a,t,rfl,st⟩
    exact st.1
  · intro h
    exact ⟨.fire,false,rfl,h,rfl⟩

theorem fairRun : path.IsFairExecution tasks := by
  refine ⟨⟨rfl, ?_⟩, (Path.fair_iff_of_finite _ _ (xs := [_,_]) rfl).2 ?_⟩
  · rintro (_ | _ | n) a t he
    · cases he; rfl
    · cases he; rfl
    · contradiction
  · intro c
    exact fun on => Bool.false_ne_true ((enabled _).mp on)

/-- Only cancellation closes the initially enabled task, despite neither
observed event belonging to it. -/
private theorem closes (j : ℕ) : path.Closes tasks () j ↔ j = 1 := by
  cases j with
  | zero =>
    constructor
    · rintro ⟨a,s,he,h⟩
      cases he
      exact h.elim (fun mem => nomatch mem) (fun off => (off ((enabled true).2 rfl)).elim)
    · intro h; cases h
  | succ j =>
    cases j with
    | zero =>
      exact ⟨fun _ => rfl, fun _ => ⟨_,_,rfl,Or.inr (fun on => Bool.false_ne_true ((enabled _).mp on))⟩⟩
    | succ j =>
      constructor
      · rintro ⟨a,s,he,_⟩; contradiction
      · intro h; cases h

def time (lag : ℝ≥0) : ℕ → ℝ≥0
  | 0 | 1 => 0
  | _+2 => lag

private theorem ordered (lag : ℝ≥0) : Monotone (time lag) := by
  apply monotone_nat_of_le_succ
  rintro (_ | _ | n)
  · exact le_rfl
  · exact zero_le
  · exact le_rfl

private theorem finiteTail : ¬ ∀ n, (path.events.get? n).isSome := fun all => nomatch all 2

private theorem terminal (n : ℕ) : path.stateAt (n+2) = false := by
  induction n with
  | zero => rfl
  | succ _ ih => exact ih

/-- A finite deadline charges the entire gap before the disabling input,
including equality at the upper endpoint and simultaneous timestamps. -/
theorem finiteDeadline (lag : ℝ≥0) :
    path.Admissible tasks (fun _ => some one) (time lag) ↔ lag ≤ 1 := by
  constructor
  · intro T
    obtain ⟨j,_,close,due⟩ := T.wait () 0 one rfl ((enabled true).2 rfl)
    obtain rfl := (closes _).mp close
    simpa [time, one] using due
  · intro short
    refine ⟨rfl, ordered lag, fun inf => (finiteTail inf).elim, ?_⟩
    rintro ⟨⟩ n b hb on
    cases hb
    rcases n with _ | _ | n
    · exact ⟨1, Nat.zero_le _, (closes 1).2 rfl, by simpa [time,one] using short⟩
    · exact ⟨1, le_rfl, (closes 1).2 rfl, by simpa [time,one] using short⟩
    · exact (Bool.false_ne_true ((terminal n).symm.trans ((enabled _).mp on))).elim

theorem tiedAllowed_delayForbidden :
    path.Admissible tasks (fun _ => some one) (time 0) ∧
    ¬ path.Admissible tasks (fun _ => some one) (time 2) := by
  rw [finiteDeadline, finiteDeadline]
  exact ⟨zero_le, not_le_of_gt one_lt_two⟩

/-- Both events now have time two. Only the initial boundary accounts for
the wait, because the gap between the two events is zero. -/
theorem initialWaitForbidden : ¬ path.Admissible tasks (fun _ => some one)
    (fun n => if n = 0 then 0 else 2) := by
  intro T
  obtain ⟨j, _, h, due⟩ := T.wait () 0 one rfl ((enabled true).2 rfl)
  obtain rfl := (closes j).mp h
  simp [one] at due

private def free := fun _ : tasks.Task => (none : Option Duration)

private def freeClock (lag : ℝ≥0) : Path.Clock fairRun free :=
  ⟨time lag, rfl, ordered lag, fun inf => (finiteTail inf).elim, fun _ _ _ hb => nomatch hb⟩

private def mark : path.EventOccurrence := ⟨0,rfl⟩
private def cancel : path.EventOccurrence := ⟨1,rfl⟩

/-- On the bounded path the worst absolute time of cancellation is exactly
one. The clock attaining it has the mark at zero. -/
theorem absoluteCancellation :
    Path.timeUntil fairRun (fun _ => some one) ⟨⟨time 1, (finiteDeadline 1).2 le_rfl⟩⟩ cancel = 1 := by
  apply le_antisymm
  · apply iSup_le
    intro T
    obtain ⟨j, _, close, due⟩ := T.property.wait () 0 one rfl ((enabled true).2 rfl)
    obtain rfl := (closes j).mp close
    rw [T.property.origin, zero_add] at due
    exact ENNReal.coe_le_coe.mpr due
  · apply le_iSup_of_le (⟨time 1, (finiteDeadline 1).2 le_rfl⟩ : Path.Clock fairRun (fun _ => some one))
    exact le_rfl

/-- The reverse observation already occurred, even on the path whose forward
elapsed times have infinite supremum. -/
theorem earlierObservation :
    Path.timeBetween fairRun free ⟨freeClock 0⟩ cancel mark = 0 :=
  Path.timeBetween_eq_zero_of_le _ _ _ _ _ (Nat.zero_le _)

/-- Removing the deadline leaves the same fair path with arbitrarily long
genuine elapsed times. Both observations and clocks are inhabited. -/
theorem removedBound :
    Path.timeBetween fairRun free ⟨freeClock 0⟩ mark cancel = ⊤ := by
  apply ENNReal.iSup_coe_eq_top.mpr
  rintro ⟨b, upper⟩
  have h := upper (Set.mem_range_self (freeClock (b+1)))
  change b + 1 - 0 ≤ b at h
  rw [tsub_zero] at h
  exact (lt_add_one b).not_ge h

end Disablement
end IOATaskDeadlineChecks

open DistributedAlgorithms.IOA.DecisionNetwork
open IOATaskDeadlineChecks

#print axioms Path.fair_iff_of_finite
#print axioms Path.Admissible.firstClose
#print axioms Path.Admissible.service
#print axioms Path.timeUntil
#print axioms Path.timeBetween
#print axioms Path.timeBetween_le_iff
#print axioms Path.timeBetween_eq_zero_of_le
#print axioms Path.clock_nonempty_of_finite_tasks
#print axioms Path.firstOccurrence_spec
#print axioms Path.firstOccurrence_le
#print axioms Path.latestOccurrence_spec
#print axioms Path.poststate
#print axioms Path.preserves_from
#print axioms filled_step
#print axioms waitingOrReceived_step
#print axioms send_enabled
#print axioms deliver_enabled
#print axioms decide_enabled
#print axioms clock_nonempty
#print axioms peer_filled_by
#print axioms ready_by
#print axioms decision_by
#print axioms allDecided
#print axioms timeToDecide_le
#print axioms TwoProcess.fairRun
#print axioms TwoProcess.admissible
#print axioms TwoProcess.inputs
#print axioms TwoProcess.firstPositions
#print axioms TwoProcess.threePhases
#print axioms TwoProcess.repeatedInputsFIFO
#print axioms TwoProcess.frozenClockForbidden
#print axioms singletonReady
#print axioms Disablement.fairRun
#print axioms Disablement.finiteDeadline
#print axioms Disablement.tiedAllowed_delayForbidden
#print axioms Disablement.initialWaitForbidden
#print axioms Disablement.absoluteCancellation
#print axioms Disablement.earlierObservation
#print axioms Disablement.removedBound
