import DistributedAlgorithms.IOA.MMTGeneralTimed
import Mathlib.Tactic.Linarith
import DistributedAlgorithms.IOA.GeneralTimedFIFO
import DistributedAlgorithms.IOA.GeneralTimedTrace
import Mathlib.Tactic.Ring
import DistributedAlgorithms.IOA.MMT
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Positivity

/-!
# Finite-task MMT cannot express per-message FIFO timing

Send more messages in a short burst than there are active episode clocks and one
cut clock. A monotone change to the burst can advance an unrepresented send
timestamp while leaving the MMT configuration at the cut unchanged. Positive
lower bounds cannot fire in a sufficiently short burst, and finite upper bounds
have slack there. FIFO receives at their original deadlines expose the change.
-/

namespace DistributedAlgorithms.IOA.MMT
namespace ShortPrefix

private def NonnegStarts (A : Automaton S Act n) (c : Config S n) : Prop :=
  ∀ k, taskEnabled A c.state k → 0 ≤ c.start k

private theorem nonnegStarts_step {A : Automaton S Act n} {c c' : Config S n}
    {e : TimedAction Act} (h : Step A c e c') (h₀ : 0 ≤ c.time)
    (hs : NonnegStarts A c) : NonnegStarts A c' := by
  intro k enabled
  by_cases before : taskEnabled A c.state k
  · by_cases fires : A.task e.action = some k
    · rw [h.start_reset k enabled (Or.inr fires)]
      exact h₀.trans h.time_ge
    · rw [h.start_preserve k before enabled fires]
      exact hs k before
  · rw [h.start_reset k enabled (Or.inl before)]
    exact h₀.trans h.time_ge

private def retime (f : Real → Real) (c : Config S n) : Config S n :=
  ⟨c.state, f c.time, fun k => f (c.start k)⟩

private def retimeAction (f : Real → Real) (e : TimedAction Act) : TimedAction Act :=
  ⟨e.action, f e.time⟩

private theorem retime_step {A : Automaton S Act n} {c c' : Config S n}
    {e : TimedAction Act} {w : Real} {f : Real → Real}
    (step : Step A c e c') (mono : Monotone f) (zero : f 0 = 0)
    (ceiling : f w ≤ w) (short : e.time ≤ w) (starts : NonnegStarts A c)
    (lowerGap : ∀ k, A.lower k = 0 ∨ w < A.lower k)
    (upperGap : ∀ k u, A.upper k = some u → w < u) :
    Step A (retime f c) (retimeAction f e) (retime f c') := by
  refine ⟨step.base_step, mono step.time_ge, congrArg f step.time_eq, ?_, ?_, ?_, ?_⟩
  · intro k fires
    have active := taskEnabled_of_step A step.base_step fires
    have permitted := step.lower_bound k fires
    have nonneg := starts k active
    rcases lowerGap k with clean | positive
    · simpa [retime, retimeAction, clean] using mono (show c.start k ≤ e.time by linarith)
    · linarith
  · intro k u active bound
    have nonneg : 0 ≤ f (c.start k) := by simpa [zero] using mono (starts k active)
    change f e.time ≤ f (c.start k) + u
    have event := (mono short).trans ceiling
    linarith [upperGap k u bound]
  · intro k after changed
    exact congrArg f (step.start_reset k after changed)
  · intro k before after fires
    exact congrArg f (step.start_preserve k before after fires)

/-- A monotone retiming of a sufficiently short MMT execution preserves its steps. -/
private theorem retime_execution {A : Automaton S Act n} {c c' : Config S n}
    {events : List (TimedAction Act)} {w : Real} {f : Real → Real}
    (run : TimedExecution A c events c') (mono : Monotone f) (zero : f 0 = 0)
    (ceiling : f w ≤ w) (startTime : 0 ≤ c.time) (starts : NonnegStarts A c)
    (short : c'.time ≤ w)
    (lowerGap : ∀ k, A.lower k = 0 ∨ w < A.lower k)
    (upperGap : ∀ k u, A.upper k = some u → w < u) :
    TimedExecution A (retime f c) (events.map (retimeAction f)) (retime f c') := by
  induction run with
  | nil _ => exact .nil _
  | cons step tail ih =>
    have event : _ ≤ w := (le_of_eq step.time_eq.symm).trans (tail.time_mono.trans short)
    exact .cons (retime_step step mono zero ceiling event starts lowerGap upperGap)
      (ih (startTime.trans step.time_le) (nonnegStarts_step step startTime starts) short)

private theorem events_after_start {A : Automaton S Act n} {c c' : Config S n}
    {events : List (TimedAction Act)} (run : TimedExecution A c events c') :
    ∀ e ∈ events, c.time ≤ e.time := by
  induction run with
  | nil _ => simp
  | cons step tail ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact step.time_ge
    · exact step.time_le.trans (ih e he)

private theorem cut_at {A : Automaton S Act n} {c c' : Config S n}
    {events : List (TimedAction Act)} {w : Real} (run : TimedExecution A c events c')
    (bound : c.time ≤ w) :
    ∃ left right cut, events = left ++ right ∧ TimedExecution A c left cut ∧
      TimedExecution A cut right c' ∧ cut.time ≤ w ∧
      (∀ e ∈ left, e.time ≤ w) ∧ (∀ e ∈ right, w < e.time) := by
  induction run with
  | nil c => exact ⟨[], [], c, rfl, .nil _, .nil _, bound, by simp, by simp⟩
  | @cons c u t e events step tail ih =>
    by_cases h : e.time ≤ w
    · obtain ⟨left,right,cut,join,pre,post,cutBound,leftBound,rightBound⟩ :=
        ih (step.time_eq.trans_le h)
      refine ⟨e :: left, right, cut, by simp [join], .cons step pre, post, cutBound, ?_, rightBound⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact h
      · exact leftBound p hp
    · refine ⟨[], e :: events, c, rfl, .nil _, .cons step tail, bound, by simp, ?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact lt_of_not_ge h
      · exact (lt_of_not_ge h).trans_le (step.time_eq.symm.trans_le (events_after_start tail p hp))

end ShortPrefix
end DistributedAlgorithms.IOA.MMT

namespace DistributedAlgorithms.IOA.GeneralTimedFIFO

open GeneralTimed

/-- The discrete occurrences of an execution, annotated by their absolute clocks. -/
private inductive TraceFrom {M : Type} (d : Real) : State M → List (Action M × Real) → Real → Prop where
  | nil {s finish} (time : s.clock ≤ finish)
      (bounds : ∀ p ∈ s.queue, finish ≤ p.deadline) : TraceFrom d s [] finish
  | cons {s t a time tail finish} (ordered : s.clock ≤ time)
      (bounds : ∀ p ∈ s.queue, time ≤ p.deadline)
      (step : Discrete d ⟨time, s.queue⟩ a t) (rest : TraceFrom d t tail finish) :
      TraceFrom d s ((a,time) :: tail) finish

private theorem discrete_clock {d : Real} {s t : State M} {a : Action M}
    (h : Discrete d s a t) : t.clock = s.clock := by
  cases a with
  | send _ => subst t; rfl
  | receive _ => rcases h with ⟨_, _, _, rfl⟩; rfl

private theorem TraceFrom.earlier {d later now : Real} {queue : List (Packet M)}
    {word : List (Action M × Real)} {finish : Real}
    (run : TraceFrom d ⟨later, queue⟩ word finish) (h : now ≤ later) :
    TraceFrom d ⟨now, queue⟩ word finish := by
  cases run with
  | nil ordered bounds => exact .nil (h.trans ordered) bounds
  | cons ordered bounds step tail => exact .cons (h.trans ordered) bounds step tail

private theorem traceFrom_of_execution {d : Real} {s t : State M} {events : List (Event (Action M))}
    (run : GeneralTimed.Execution (automaton M d) s events t)
    (valid : ∀ p ∈ s.queue, s.clock ≤ p.deadline) (nonneg : 0 ≤ d) :
    TraceFrom d s (observe role s.clock events).1 (observe role s.clock events).2 := by
  induction run with
  | nil _ => exact .nil le_rfl valid
  | @cons s u t e es h rest ih =>
    cases e with
    | act a =>
      change Discrete d s a u at h
      have equal := discrete_clock h
      have valid' : ∀ p ∈ u.queue, u.clock ≤ p.deadline := by
        cases a with
        | send m =>
          change u = ⟨s.clock, s.queue ++ [⟨m, s.clock + d⟩]⟩ at h
          subst u
          intro p hp
          simp only [List.mem_append, List.mem_singleton] at hp
          rcases hp with old | rfl
          · exact valid p old
          · exact le_add_of_nonneg_right nonneg
        | receive m =>
          rcases h with ⟨deadline, tail, hq, rfl⟩
          intro p hp
          exact valid p (by rw [hq]; exact List.mem_cons_of_mem _ hp)
      have visible' : visible role a = true := by cases a <;> rfl
      simp only [observe, visible', ite_true]
      have next := ih valid'
      rw [equal] at next
      exact .cons le_rfl valid h next
    | wait δ =>
      change Delay s δ u at h
      rcases h with ⟨pos, bound, rfl⟩
      have next := ih bound
      simp only [observe]
      exact next.earlier (le_add_of_nonneg_right pos.le)

private theorem TraceFrom.to_execution {d : Real} {s : State M}
    {word : List (Action M × Real)} {finish : Real} (h : TraceFrom d s word finish) :
    ∃ events t, GeneralTimed.Execution (automaton M d) s events t ∧ observe role s.clock events = (word,finish) := by
  induction h with
  | @nil s finish ordered bounds =>
    rcases ordered.eq_or_lt with eq | lt
    · exact ⟨[], s, .nil _, by simp [observe, eq]⟩
    · have delta : s.clock + (finish - s.clock) = finish := by ring
      have step : Delay s (finish-s.clock) ⟨finish, s.queue⟩ :=
        ⟨sub_pos.mpr lt, by simpa only [delta] using bounds, by rw [delta]⟩
      exact ⟨[.wait (finish-s.clock)], _, .cons step (.nil _), by simp [observe, delta]⟩
  | @cons s t a time tail finish ordered bounds step rest ih =>
    obtain ⟨es, final, run, obs⟩ := ih
    have visible' : visible role a = true := by cases a <;> rfl
    have clock : t.clock = time := discrete_clock step
    rcases ordered.eq_or_lt with eq | lt
    · have step' : Discrete d s a t := by simpa [← eq] using step
      exact ⟨.act a :: es, final, .cons step' run, by simp [observe, visible', ← clock, eq, obs]⟩
    · have delta : s.clock + (time - s.clock) = time := by ring
      have wait : Delay s (time-s.clock) ⟨time, s.queue⟩ :=
        ⟨sub_pos.mpr lt, by simpa only [delta] using bounds, by rw [delta]⟩
      exact ⟨.wait (time-s.clock) :: .act a :: es, final, .cons wait (.cons step run),
        by simp [observe, visible', ← clock, obs]⟩

private theorem traceFrom_iff {d : Real} (hd : 0 ≤ d) {word : List (Action M × Real)} {finish : Real} :
    TraceFrom d ⟨0, []⟩ word finish ↔
      GeneralTimedTrace.HasFiniteTrace (automaton M d) (word, finish) := by
  constructor
  · intro run
    obtain ⟨events, t, exec, obs⟩ := run.to_execution
    exact ⟨_, events, t, ⟨⟨rfl,rfl⟩, exec⟩, obs⟩
  · rintro ⟨s, events, t, ⟨hs, run⟩, obs⟩
    have hs' : s = ⟨0, []⟩ := by
      rcases s with ⟨c,q⟩
      change c = 0 ∧ q = [] at hs
      rcases hs with ⟨rfl,rfl⟩
      rfl
    subst s
    change observe role 0 events = _ at obs
    have candidate := traceFrom_of_execution run (by simp) hd
    change TraceFrom d ⟨0, []⟩ (observe role 0 events).1 (observe role 0 events).2 at candidate
    simpa only [obs] using candidate

namespace SaturatedBurst

/-- Timestamped sends of one payload, with one occurrence for each list entry. -/
def sends (payload : M) (xs : List Real) : List (Action M × Real) :=
  xs.map fun t => (.send payload, t)

/-- Timestamped receives of one payload, with one occurrence for each list entry. -/
def receives (payload : M) (xs : List Real) : List (Action M × Real) :=
  xs.map fun t => (.receive payload, t)

private def packets (payload : M) (d : Real) (xs : List Real) : List (Packet M) :=
  xs.map fun t => ⟨payload, t + d⟩

private theorem exactReceives (payload : M) {d now finish : Real} {xs : List Real}
    (sorted : xs.Pairwise (· ≤ ·))
    (clock : now ≤ finish) (next : ∀ t ∈ xs, now ≤ t + d)
    (bound : ∀ t ∈ xs, t + d ≤ finish) :
    TraceFrom d ⟨now, packets payload d xs⟩ (receives payload (xs.map (· + d))) finish := by
  induction xs generalizing now with
  | nil => exact .nil clock (by simp [packets])
  | cons x xs ih =>
    rw [List.pairwise_cons] at sorted
    refine .cons (t := ⟨x+d, packets payload d xs⟩) (next x (by simp)) ?_ ?_ ?_
    · intro p hp
      simp only [packets, List.mem_map] at hp
      obtain ⟨y, hy, rfl⟩ := hp
      rcases List.mem_cons.mp hy with rfl | hy
      · exact le_rfl
      · exact add_le_add_left (sorted.1 y hy) d
    · exact ⟨x+d, packets payload d xs, rfl, rfl⟩
    · exact ih sorted.2 (bound x (by simp))
        (fun y hy => add_le_add_left (sorted.1 y hy) d)
        (fun y hy => bound y (List.mem_cons_of_mem _ hy))

private theorem addSends (payload : M) {d w now finish : Real} {xs : List Real} {queue : List (Packet M)}
    {tail : List (Action M × Real)} (hd : w ≤ d)
    (sorted : xs.Pairwise (· ≤ ·)) (clock : now ≤ w)
    (future : ∀ x ∈ xs, now ≤ x ∧ x ≤ w) (valid : ∀ p ∈ queue, w ≤ p.deadline)
    (next : ∀ endTime ≤ w, TraceFrom d ⟨endTime, queue ++ packets payload d xs⟩ tail finish)
    (nonneg : 0 ≤ now) :
    TraceFrom d ⟨now, queue⟩ (sends payload xs ++ tail) finish := by
  induction xs generalizing now queue with
  | nil => simpa [sends, packets] using next now clock
  | cons x xs ih =>
    rw [List.pairwise_cons] at sorted
    have hnow := future x (by simp)
    refine .cons hnow.1 (fun p hp => hnow.2.trans (valid p hp)) rfl ?_
    apply ih sorted.2 hnow.2
    · intro y hy
      exact ⟨sorted.1 y hy, (future y (List.mem_cons_of_mem _ hy)).2⟩
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact valid p hp
      · rcases List.mem_singleton.mp hp with rfl
        exact hd.trans (le_add_of_nonneg_left (nonneg.trans hnow.1))
    · intro endTime endBound
      simpa only [packets, List.map_cons, List.append_assoc, List.singleton_append]
        using next endTime endBound
    · exact nonneg.trans hnow.1

/-- A short burst can deliver each queued occurrence exactly at its own deadline. -/
theorem saturated_burst (payload : M) {d w : Real} {xs : List Real} (hw : 0 ≤ w) (hd : w ≤ d)
    (sorted : xs.Pairwise (· ≤ ·)) (inside : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ w) :
    GeneralTimedTrace.HasFiniteTrace (automaton M d)
      (sends payload xs ++ receives payload (xs.map (· + d)), w+d) := by
  apply (traceFrom_iff (hw.trans hd)).mp
  apply addSends payload hd sorted hw inside (by simp) _ le_rfl
  intro now hnow
  change TraceFrom d ⟨now, packets payload d xs⟩ (receives payload (xs.map (· + d))) (w+d)
  exact exactReceives payload sorted (hnow.trans (le_add_of_nonneg_right (hw.trans hd)))
    (fun x hx => hnow.trans (hd.trans (le_add_of_nonneg_left (inside x hx).1)))
    (fun x hx => add_le_add_left (inside x hx).2 d)

private theorem stripSends (payload : M) {d finish : Real} {s : State M} {xs : List Real}
    {tail : List (Action M × Real)}
    (run : TraceFrom d s (sends payload xs ++ tail) finish) :
    ∃ now, TraceFrom d ⟨now, s.queue ++ packets payload d xs⟩ tail finish := by
  induction xs generalizing s with
  | nil => exact ⟨s.clock, by simpa [sends, packets] using run⟩
  | cons x xs ih =>
    change TraceFrom d s ((.send payload, x) :: (sends payload xs ++ tail)) finish at run
    cases run with
    | @cons _ t _ _ _ _ _ _ send tailRun =>
      change t = (⟨x, s.queue ++ [⟨payload,x+d⟩]⟩ : State M) at send
      subst t
      obtain ⟨now, next⟩ := ih tailRun
      exact ⟨now, by simpa [packets, List.append_assoc] using next⟩

private theorem receiveBound (payload : M) {d finish : Real} {s : State M} {xs ys : List Real}
    (queue : s.queue = packets payload d xs)
    (run : TraceFrom d s (receives payload ys) finish)
    (hlen : ys.length = xs.length) :
    List.Forall₂ (fun x y => y ≤ x+d) xs ys := by
  induction ys generalizing s xs with
  | nil => cases xs with
    | nil => exact .nil
    | cons _ _ => simp at hlen
  | cons y ys ih =>
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      change TraceFrom d s ((.receive payload,y) :: receives payload ys) finish at run
      cases run with
      | cons _ bounds receive rest =>
        rcases receive with ⟨deadline, pending, head, rfl⟩
        have packetEq : (⟨payload, x+d⟩ : Packet M) = ⟨payload,deadline⟩ ∧
            packets payload d xs = pending := by
          simpa only [packets, List.map_cons, List.cons.injEq] using queue.symm.trans head
        refine .cons (bounds ⟨payload,x+d⟩ (by rw [queue]; simp [packets])) ?_
        exact ih packetEq.2.symm rest (by simpa using hlen)

/-- In a send burst followed by a complete drain, each paired receive meets its own send deadline. -/
theorem receive_deadlines (payload : M) {d finish : Real} (hd : 0 ≤ d) {xs ys : List Real}
    (run : GeneralTimedTrace.HasFiniteTrace (automaton M d) (sends payload xs ++ receives payload ys, finish))
    (hlen : ys.length = xs.length) :
    List.Forall₂ (fun x y => y ≤ x+d) xs ys := by
  obtain ⟨_, remainder⟩ := stripSends payload ((traceFrom_iff hd).mpr run)
  exact receiveBound payload (by simp) remainder hlen

end SaturatedBurst

end DistributedAlgorithms.IOA.GeneralTimedFIFO

open DistributedAlgorithms.IOA.MMT

namespace DistributedAlgorithms.IOA.FIFOTiming

private theorem shortWindow (A : MMT.Automaton S Act n) {d : Real} (hd : 0 < d) :
    ∃ w, 0 < w ∧ w < d ∧ (∀ k, A.lower k = 0 ∨ w < A.lower k) ∧
      (∀ k u, A.upper k = some u → w < u) := by
  classical
  let lowers := (Finset.univ.image A.lower).filter (0 < ·)
  let uppers := Finset.univ.image fun k => (A.upper k).getD d
  let bounds := insert d (lowers ∪ uppers)
  have member : d ∈ bounds := Finset.mem_insert_self _ _
  let m := bounds.min' ⟨d, member⟩
  have mp : 0 < m := by
    have hm : m ∈ bounds := Finset.min'_mem _ _
    rcases Finset.mem_insert.mp hm with eq | rest
    · rwa [eq]
    · rcases Finset.mem_union.mp rest with lo | hi
      · exact (Finset.mem_filter.mp lo).2
      · obtain ⟨k, _, eq⟩ := Finset.mem_image.mp hi
        rw [← eq]
        cases h : A.upper k with
        | none => exact hd
        | some u => exact A.upper_pos k u h
  have below : ∀ t ∈ bounds, m / 2 < t := by
    intro t ht
    have le : m ≤ t := Finset.min'_le _ _ ht
    linarith
  refine ⟨m/2, by linarith, below d member, ?_, ?_⟩
  · intro k
    rcases (A.lower_nonneg k).eq_or_lt with eq | pos
    · exact Or.inl eq.symm
    · refine Or.inr (below _ (Finset.mem_insert_of_mem ?_))
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), pos⟩)
  · intro k u hu
    refine below _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_))
    apply Finset.mem_image.mpr
    exact ⟨k, Finset.mem_univ _, by simp [hu]⟩

private theorem manyTimes (n : Nat) {w : Real} (hw : 0 < w) :
    ∃ xs : List Real, xs.length = n + 2 ∧ xs.Pairwise (· < ·) ∧
      ∀ x ∈ xs, 0 < x ∧ x ≤ w := by
  let scale (i : Nat) : Real := w * ((i : Real) + 1) / ((n : Real) + 3)
  have divp : 0 < (n : Real) + 3 := by positivity
  refine ⟨(List.range (n+2)).map scale, by simp, ?_, ?_⟩
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simp only [List.getElem_map, List.getElem_range]
    apply (div_lt_div_iff_of_pos_right divp).mpr
    have between : (i : Real) < j := by exact_mod_cast hij
    exact mul_lt_mul_of_pos_left (by linarith) hw
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have ibi : i < n+2 := List.mem_range.mp hi
    change 0 < w * ((i : Real) + 1) / ((n : Real) + 3) ∧ _ ≤ w
    refine ⟨by positivity, (div_le_iff₀ divp).mpr ?_⟩
    have bound : (i : Real) < (n : Real) + 2 := by exact_mod_cast ibi
    nlinarith

private theorem move_one {n : Nat} {xs : List Real} (length : xs.length = n+2)
    (distinct : xs.Pairwise (· < ·)) (positive : ∀ x ∈ xs, 0 < x)
    (clock : Real) (start : Fin n → Real) :
    ∃ s ∈ xs, ∃ f : Real → Real, Monotone f ∧ f 0 = 0 ∧
      (∀ x, f x ≤ x) ∧ f clock = clock ∧ (∀ k, f (start k) = start k) ∧ f s < s := by
  classical
  let fixedTimes := insert clock (Finset.univ.image start)
  have cardProtected : fixedTimes.card ≤ n+1 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      ((Finset.card_image_le).trans_eq (Fintype.card_fin n)) 1)
  have cardTimes : xs.toFinset.card = n+2 := by
    have nodup : xs.Nodup := distinct.imp (fun h => ne_of_lt h)
    rwa [List.toFinset_card_of_nodup nodup]
  have notSubset : ¬ xs.toFinset ⊆ fixedTimes := by
    intro subset
    have h := Finset.card_le_card subset
    omega
  obtain ⟨s, sm, fresh⟩ := Finset.not_subset.mp notSubset
  have sx : s ∈ xs := List.mem_toFinset.mp sm
  let below := (insert 0 fixedTimes).filter (· < s)
  have zeroBelow : 0 ∈ below := by simp [below, positive s sx]
  let boundary := below.max' ⟨0, zeroBelow⟩
  have boundMem : boundary ∈ below := Finset.max'_mem _ _
  have less : boundary < s := (Finset.mem_filter.mp boundMem).2
  have zero : 0 ≤ boundary := Finset.le_max' _ _ zeroBelow
  let f : Real → Real := fun x => if boundary < x ∧ x ≤ s then boundary else x
  have fixed : ∀ x ∈ fixedTimes, f x = x := by
    intro x hx
    by_cases h : x < s
    · have member : x ∈ below := by simp [below, hx, h]
      have bound : x ≤ boundary := Finset.le_max' _ _ member
      simp [f, not_lt_of_ge bound]
    · have ne : x ≠ s := fun eq => fresh (eq ▸ hx)
      have after : s < x := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm ne)
      simp [f, not_le_of_gt after]
  refine ⟨s, sx, f, ?_, by simp [f, not_lt_of_ge zero], ?_, ?_, ?_, ?_⟩
  · intro x y xy
    dsimp [f]
    split <;> split <;> rename_i hx hy
    · exact le_rfl
    · exact le_trans hx.1.le xy
    · by_contra! bad
      exact hx ⟨bad, xy.trans hy.2⟩
    · exact xy
  · intro x
    dsimp [f]
    split
    · rename_i hx
      exact hx.1.le
    · exact le_rfl
  · exact fixed _ (Finset.mem_insert_self _ _)
  · intro k
    exact fixed _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
  · simp [f, less]

end DistributedAlgorithms.IOA.FIFOTiming
namespace DistributedAlgorithms.IOA.MMTFIFOExpressiveness

open MMT
open MMT.ShortPrefix
open GeneralTimedFIFO.SaturatedBurst
open FIFOTiming

private abbrev Letter (M : Type) := GeneralTimedFIFO.Action M
private abbrev Word (M : Type) := List (Letter M × Real)

private def observeAction (A : MMT.Automaton S Act n) (decode : Act → Option (Letter M))
    (e : TimedAction Act) : Option (Letter M × Real) :=
  if IOA.external A.base e.action then (decode e.action).map (fun a => (a, e.time)) else none

private def observed (A : MMT.Automaton S Act n) (decode : Act → Option (Letter M))
    (events : List (TimedAction Act)) : Word M :=
  events.filterMap (observeAction A decode)

private theorem observed_as_trace (A : MMT.Automaton S Act n) (decode : Act → Option (Letter M))
    (es : List (TimedAction Act)) :
    observed A decode es =
      (timedTrace A es).filterMap (fun e => (decode e.action).map fun a => (a,e.time)) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [observed, timedTrace] at ih ⊢
    cases h : IOA.external A.base e.action <;>
      simp [observeAction, List.filterMap_cons, h, ih]

private theorem observed_map (A : MMT.Automaton S Act n) (decode : Act → Option (Letter M))
    (f : Real → Real) (es : List (TimedAction Act)) :
    observed A decode (es.map (retimeAction f)) =
      (observed A decode es).map (fun x => (x.1, f x.2)) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases ext : IOA.external A.base e.action <;> cases label : decode e.action <;>
      simp [observed, observeAction, retimeAction, ext, label] at ih ⊢ <;> rw [ih]

private theorem observed_time {A : MMT.Automaton S Act n} {decode : Act → Option (Letter M)}
    {es : List (TimedAction Act)} {a : Letter M × Real} (h : a ∈ observed A decode es) :
    ∃ e ∈ es, a.2 = e.time := by
  obtain ⟨e, he, lab⟩ := List.mem_filterMap.mp h
  refine ⟨e, he, ?_⟩
  cases ext : IOA.external A.base e.action <;>
    cases label : decode e.action <;>
    simp [observeAction, ext, label] at lab
  exact (congrArg Prod.snd lab).symm

private theorem split_observed (payload : M) {A : MMT.Automaton S Act n} {decode : Act → Option (Letter M)}
    {before after : List (TimedAction Act)} {xs : List Real} {w d : Real} (hw : w < d)
    (good : ∀ x ∈ xs, 0 < x ∧ x ≤ w)
    (pre : ∀ e ∈ before, e.time ≤ w) (post : ∀ e ∈ after, w < e.time)
    (word : observed A decode (before ++ after) =
      sends payload xs ++ receives payload (xs.map (· + d))) :
    observed A decode before = sends payload xs ∧ observed A decode after = receives payload (xs.map (· + d)) := by
  change List.filterMap _ _ = _ at word
  rw [List.filterMap_append] at word
  change observed A decode before ++ observed A decode after = _ at word
  let early : Letter M × Real → Bool := fun pair => decide (pair.2 ≤ w)
  have left : (observed A decode before).filter early = observed A decode before := by
    apply List.filter_eq_self.mpr
    intro a ha
    obtain ⟨e, he, ht⟩ := observed_time ha
    simpa [early, ht] using pre e he
  have right : (observed A decode after).filter early = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    obtain ⟨e, he, ht⟩ := observed_time ha
    simp [early, ht, not_le_of_gt (post e he)]
  have sent : (sends payload xs).filter early = sends payload xs := by
    apply List.filter_eq_self.mpr
    rintro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    simpa [early] using (good x hx).2
  have received : (receives payload (xs.map (· + d))).filter early = [] := by
    apply List.filter_eq_nil_iff.mpr
    rintro a ha
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
    have h : w < x + d := by linarith [(good x hx).1]
    simp [early, not_le_of_gt h]
  have prefixEqual := congrArg (List.filter early) word
  simp only [List.filter_append, left, right, sent, received, List.append_nil] at prefixEqual
  refine ⟨prefixEqual, ?_⟩
  rw [prefixEqual] at word
  exact List.append_cancel_left word

private theorem all_equal_if_retained {xs : List Real} {f : Real → Real} {d : Real}
    (bound : List.Forall₂ (fun x y => y ≤ x+d) (xs.map f) (xs.map (· + d))) :
    ∀ s ∈ xs, s ≤ f s := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases bound with
    | cons step tail =>
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · linarith
      · exact ih tail s hs

/-- Realizable finite timed words of the translated MMT, with arbitrary relabeling
and hiding of its visible events. Elapsed time is forgotten. -/
private def MMTHasWord (A : MMT.Automaton S Act n) (decode : Act → Option (Letter M)) (word : Word M) : Prop :=
  ∃ obs, GeneralTimedTrace.HasFiniteTrace (MMTGeneralTimed.toGeneralTimed A) obs ∧
    obs.1.filterMap (fun pair => (decode pair.1).map fun a => (a,pair.2)) = word

private theorem mmtHasWord_iff (A : MMT.Automaton S Act n) (decode : Act → Option (Letter M))
    (word : Word M) : MMTHasWord A decode word ↔
      ∃ c es t, FiniteRun A c es t ∧ observed A decode es = word := by
  constructor
  · rintro ⟨obs, ⟨s, es, t, run, obsEq⟩, wordEq⟩
    obtain ⟨c, final, mmt, _⟩ := MMTGeneralTimed.gta_to_mmt_finiteRun run
    refine ⟨c, _, final, mmt, ?_⟩
    rw [← obsEq, MMTGeneralTimed.observe_eq_timedTrace] at wordEq
    simpa [observed_as_trace, List.filterMap_map, Function.comp_def] using wordEq
  · rintro ⟨c, es, t, run, rfl⟩
    let events := MMTGeneralTimed.liftEvents 0 es
    refine ⟨_, ⟨_, events, _, MMTGeneralTimed.mmt_to_gta_finiteRun run, rfl⟩, ?_⟩
    have lifted : MMTGeneralTimed.extractTimedActions 0 events = es := by
      simpa [events, run.1.2.1] using MMTGeneralTimed.extractTimedActions_liftEvents run.2
    rw [MMTGeneralTimed.observe_eq_timedTrace, lifted]
    simp [observed_as_trace, List.filterMap_map]

/-- The timed FIFO with positive delay cannot be matched by a finite-task MMT.
The separation already holds for finite sequences of timestamped visible actions
and permits hiding or relabeling arbitrary MMT actions. -/
private theorem fifo_not_mmt (payload : M) (A : MMT.Automaton S Act n) (decode : Act → Option (Letter M))
    {d : Real} (positive : 0 < d) :
    ¬ ∀ word, (∃ finish, GeneralTimedTrace.HasFiniteTrace
      (GeneralTimedFIFO.automaton M d) (word, finish)) ↔ MMTHasWord A decode word := by
  intro eq
  obtain ⟨w, hw, small, lo, hi⟩ := shortWindow A positive
  obtain ⟨xs, len, strict, inside⟩ := manyTimes n hw
  let recv := receives payload (xs.map (· + d))
  have fifo := saturated_burst payload hw.le small.le (strict.imp (fun h => le_of_lt h))
    (fun t ht => ⟨(inside t ht).1.le, (inside t ht).2⟩)
  obtain ⟨c, es, t, run, word⟩ := (mmtHasWord_iff A decode _).mp
    ((eq (sends payload xs ++ recv)).mp ⟨w+d, fifo⟩)
  obtain ⟨before, after, cut, rfl, pre, post, cutTime, early, late⟩ :=
    cut_at (w := w) run.2 (by rw [run.1.2.1]; exact hw.le)
  obtain ⟨seenBefore, seenAfter⟩ := split_observed payload small inside early late word
  obtain ⟨s, sm, f, monotone, zero, f_le, f_cut, f_start, move⟩ :=
    move_one len strict (fun x hx => (inside x hx).1) cut.time cut.start
  have starts : NonnegStarts A c := by
    intro k enabled
    rw [run.1.2.2 k enabled]
  have first := retime_execution pre monotone zero (f_le w)
    (by simp [run.1.2.1]) starts cutTime lo hi
  have cutFixed : retime f cut = cut := by
    cases cut with
    | mk state time start =>
      change f time = time at f_cut
      change ∀ k, f (start k) = start k at f_start
      simp [retime, f_cut, funext f_start]
  rw [cutFixed] at first
  have initial : Initial A (retime f c) := by
    refine ⟨run.1.1, ?_, ?_⟩
    · simp [retime, run.1.2.1, zero]
    · intro k enabled
      simpa [retime, run.1.2.2 k enabled] using zero
  have revised : observed A decode (before.map (retimeAction f) ++ after) =
      sends payload (xs.map f) ++ recv := by
    change List.filterMap _ (_ ++ _) = _
    rw [List.filterMap_append]
    change observed A decode (before.map (retimeAction f)) ++ observed A decode after = _
    rw [observed_map, seenBefore, seenAfter]
    simp [sends, recv, List.map_map, Function.comp_def]
  have mmt : MMTHasWord A decode (sends payload (xs.map f) ++ recv) :=
    (mmtHasWord_iff A decode _).mpr ⟨_, _, t, ⟨initial, first.append post⟩, revised⟩
  obtain ⟨endTime, impossible⟩ := (eq _).mpr mmt
  exact (not_le_of_gt move) ((all_equal_if_retained
    (receive_deadlines payload positive.le impossible (by simp))) s sm)

/-- Lift a timed observation along an action embedding `emb : Act₁ → Act₂`,
preserving timestamps and final elapsed time. -/
def mapObs {Act₁ Act₂ : Type} (emb : Act₁ → Act₂) (obs : List (Act₁ × Real) × Real) :
    List (Act₂ × Real) × Real :=
  (obs.1.map (fun q => (emb q.1, q.2)), obs.2)

/-- Matching external signature between `GeneralTimedFIFO` (payload `M`) and an
MMT automaton `A` over an arbitrary action type `Act`. Actions of `Act` outside
the image of `emb` are unrestricted internal or absent actions of `A`. -/
structure MatchingExternalSignature (M : Type) {State Act : Type} {n : Nat}
    (A : MMT.Automaton State Act n) where
  emb : GeneralTimedFIFO.Action M → Act
  emb_inj : Function.Injective emb
  role_emb : ∀ a, A.base.role (emb a) = GeneralTimedFIFO.role a
  ext_surj : ∀ a, IOA.external A.base a = true → ∃ b, emb b = a

/-- Exact finite-trace language equivalence between `GeneralTimedFIFO.automaton M d`
and `MMTGeneralTimed.toGeneralTimed A` under a matching external signature `sig`. -/
def SameFiniteTraces {M State Act : Type} {n : Nat}
    (d : Real) (A : MMT.Automaton State Act n)
    (sig : MatchingExternalSignature M A) : Prop :=
  ∀ obsA : List (Act × Real) × Real,
    GeneralTimedTrace.HasFiniteTrace (MMTGeneralTimed.toGeneralTimed A) obsA ↔
    ∃ obs, GeneralTimedTrace.HasFiniteTrace (GeneralTimedFIFO.automaton M d) obs ∧
      mapObs sig.emb obs = obsA

/-- A positive-delay FIFO on an inhabited message type has no finite-task MMT
with the same finite timed traces, including their final elapsed times. -/
theorem fifo_mmt_finiteTrace_separation {M S Act : Type} {n : Nat}
    {d : Real} (hd : 0 < d) (payload : M)
    (A : MMT.Automaton S Act n) (sig : MatchingExternalSignature M A) :
    ¬ SameFiniteTraces d A sig := by
  classical
  have : Nonempty (GeneralTimedFIFO.Action M) := ⟨.send payload⟩
  let decode : Act → Option (GeneralTimedFIFO.Action M) :=
    fun a => some (Function.invFun sig.emb a)
  have decoded (obs : Word M × Real) :
      (mapObs sig.emb obs).1.filterMap (fun pair => (decode pair.1).map fun a => (a,pair.2)) =
        obs.1 := by
    have inv (a : GeneralTimedFIFO.Action M) : Function.invFun sig.emb (sig.emb a) = a :=
      Function.leftInverse_invFun sig.emb_inj a
    simp [mapObs, decode, Function.comp_def, inv]
  intro same
  apply fifo_not_mmt payload A decode hd
  intro word
  constructor
  · rintro ⟨finish, fifo⟩
    exact ⟨_, (same _).mpr ⟨_, fifo, rfl⟩, decoded (word, finish)⟩
  · rintro ⟨obs, mmt, projected⟩
    obtain ⟨fifoObs, fifo, rfl⟩ := (same _).mp mmt
    rw [decoded] at projected
    exact ⟨fifoObs.2, projected ▸ fifo⟩

end DistributedAlgorithms.IOA.MMTFIFOExpressiveness
