import DistributedAlgorithms.SharedMemory.VitanyiAwerbuch.Correctness
import DistributedAlgorithms.IOA.Word
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace DistributedAlgorithms.SharedMemory.VitanyiAwerbuch

open AtomicHistory RegisterPrecedence
open scoped BigOperators

theorem Move.pending_or_reply {s t : State m readers Val} {p a}
    (move : Move p s a t) (pending : (s.phase p).busy) :
    (∃ out, a = .external (.respond (s.key p) out)) ∨
      ((t.phase p).busy ∧ t.key p = s.key p ∧
        (t.phase p).instructionsLeft + 1 = (s.phase p).instructionsLeft) := by
  cases move with
  | invoke idle _ => simp [idle, Phase.busy] at pending
  | reply ready => exact Or.inl ⟨_, rfl⟩
  | load ready =>
    rename_i input j best
    have spend := (Move.load ready).spend_load
    have active : (s.afterLoad p input j best).busy := by
      unfold State.afterLoad
      split <;> trivial
    apply Or.inr
    simp only [Function.update_self, active, State.key, true_and]
    rw [Phase.instructions_of_busy active, Phase.instructions_of_busy pending]
    simpa only [Function.update_self, Nat.add_assoc] using congrArg (fun x : Nat => x + 1) spend
  | store ready =>
    rename_i input i item
    have spend := (Move.store ready).spend_store
    have active : (State.afterStore input i item).busy := by
      unfold State.afterStore
      split <;> trivial
    apply Or.inr
    simp only [Function.update_self, active, State.key, true_and]
    rw [Phase.instructions_of_busy active, Phase.instructions_of_busy pending]
    simpa only [Function.update_self, Nat.add_assoc] using congrArg (fun x : Nat => x + 1) spend

structure InfiniteRun (m readers : Nat) (Val : Type) where
  state : Nat → State m readers Val
  label : Nat → Label (m + readers) Val
  step : ∀ i, Move (label i).1 (state i) (label i).2 (state (i + 1))

/-- A continuously pending port is eventually scheduled, from any time
after which it stays pending. Other ports have no fairness requirement. -/
def InfiniteRun.PortWeakFair (run : InfiniteRun m readers Val) (p : Fin (m + readers)) : Prop :=
  ∀ lo, (∀ i ≥ lo, ((run.state i).phase p).busy) → ∃ i ≥ lo, (run.label i).1 = p

/-- The call's key cannot change while it remains pending, and each own
step before its matching reply spends one instruction. -/
private theorem InfiniteRun.pending_without_reply (run : InfiniteRun m readers Val)
    {p : Fin (m + readers)} {key : Key} {lo : Nat}
    (pending : ((run.state lo).phase p).busy) (k : (run.state lo).key p = key)
    (noReply : ∀ i ≥ lo, ∀ out, run.label i ≠ (p, .external (.respond key out))) :
    ∀ i ≥ lo, ((run.state i).phase p).busy ∧ (run.state i).key p = key ∧
      ((run.state (i + 1)).phase p).instructionsLeft +
        (if (run.label i).1 = p then 1 else 0) = ((run.state i).phase p).instructionsLeft := by
  have spending {i : Nat} (after : lo ≤ i) (active : ((run.state i).phase p).busy)
      (keyAt : (run.state i).key p = key) :
      ((run.state (i + 1)).phase p).busy ∧ (run.state (i + 1)).key p = key ∧
        ((run.state (i + 1)).phase p).instructionsLeft +
          (if (run.label i).1 = p then 1 else 0) = ((run.state i).phase p).instructionsLeft := by
    have move := run.step i
    by_cases own : (run.label i).1 = p
    · rw [own] at move
      rcases move.pending_or_reply active with ⟨out, responded⟩ | ⟨next, stable, budget⟩
      · rw [keyAt] at responded
        exact (noReply i after out (Prod.ext own responded)).elim
      · exact ⟨next, stable.trans keyAt, by simpa only [ite_eq_left own] using budget⟩
    · have different := Ne.symm own
      exact ⟨move.other_phase different ▸ active, (move.other_key different).trans keyAt,
        by rw [ite_eq_right own, Nat.add_zero, move.other_phase different]⟩
  have alive (offset : Nat) :
      ((run.state (lo + offset)).phase p).busy ∧ (run.state (lo + offset)).key p = key := by
    induction offset with
    | zero => exact ⟨pending, k⟩
    | succ j ih =>
      have next := spending (Nat.le_add_right lo j) ih.1 ih.2
      exact ⟨next.1, next.2.1⟩
  intro i after
  have atI := alive (i - lo)
  rw [Nat.add_sub_of_le after] at atI
  exact ⟨atI.1, atI.2, (spending after atI.1 atI.2).2.2⟩

/-- Weak fairness supplies the finite number of own instructions needed
by a pending operation, even when other ports continue to write. -/
theorem InfiniteRun.pending_completes (run : InfiniteRun m readers Val)
    (p : Fin (m + readers)) (fair : run.PortWeakFair p) (lo : Nat)
    (pending : ((run.state lo).phase p).busy) :
    ∃ i ≥ lo, ∃ out, run.label i = (p, .external (.respond ((run.state lo).key p) out)) := by
  classical
  by_contra! never
  have all := run.pending_without_reply pending rfl never
  let credit (i : Nat) := ((run.state i).phase p).instructionsLeft
  have nonincrease (i j : Nat) (lower : lo ≤ i) (ordered : i ≤ j) : credit j ≤ credit i := by
    induction ordered with
    | refl => exact Nat.le_refl _
    | @step k bound ih =>
      have step := (all k (lower.trans bound)).2.2
      change credit (k + 1) + _ = credit k at step
      change credit (k + 1) ≤ credit i
      omega
  let attained (remaining : Nat) := ∃ i ≥ lo, credit i = remaining
  obtain ⟨minimumTime, lower, minimal⟩ := Nat.find_spec (show ∃ r, attained r from ⟨credit lo, lo, Nat.le_refl _, rfl⟩)
  obtain ⟨j, later, scheduled⟩ := fair minimumTime (fun i iLater => (all i (lower.trans iLater)).1)
  have dropped := (all j (lower.trans later)).2.2
  rw [ite_eq_left scheduled] at dropped
  have before := nonincrease minimumTime j lower later
  have minimum := Nat.find_min' (H := (show ∃ r, attained r from ⟨credit lo, lo, Nat.le_refl _, rfl⟩))
    (show attained (credit (j + 1)) from ⟨j + 1, by omega, rfl⟩)
  change credit (j + 1) + 1 = credit j at dropped
  omega

private theorem Move.invoke_pending {s t : State m readers Val} {p key input}
    (move : Move p s (.external (.invoke key input)) t) :
    (t.phase p).busy ∧ t.key p = key := by
  cases move
  simp [Phase.busy, State.key]

/-- An invocation by a weakly fair port receives its matching response
even if other ports stop with calls still pending. -/
theorem InfiniteRun.wait_free (run : InfiniteRun m readers Val)
    {i : Nat} {p : Fin (m + readers)} {key : Key} {input : Input Val}
    (fair : run.PortWeakFair p)
    (invoked : run.label i = (p, .external (.invoke key input))) :
    ∃ j > i, ∃ out, run.label j = (p, .external (.respond key out)) := by
  have move := run.step i
  rw [invoked] at move
  have started := Move.invoke_pending move
  obtain ⟨j, later, out, actual⟩ := run.pending_completes p fair (i + 1) started.1
  rw [started.2] at actual
  exact ⟨j, later, out, actual⟩

variable {m readers : Nat} {Val : Type}

def InfiniteRun.prefixLabels (run : InfiniteRun m readers Val) (n : Nat) :
    List (Label (m + readers) Val) := List.ofFn (fun i : Fin n => run.label i.val)

theorem InfiniteRun.prefixLabels_succ (run : InfiniteRun m readers Val) (n : Nat) :
    run.prefixLabels (n + 1) = run.prefixLabels n ++ [run.label n] := by
  simp only [prefixLabels, List.ofFn_succ_last]; rfl

theorem InfiniteRun.prefixRun (run : InfiniteRun m readers Val) (n : Nat) :
    Run (run.state 0) (run.prefixLabels n) (run.state n) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    rw [prefixLabels_succ]
    exact ih.append (.cons (run.step n) (.nil _))

private def credit (s : State m readers Val) : Nat :=
  ∑ p : Fin (m + readers), (s.phase p).instructionsLeft

private theorem silent_step_decreases {s t : State m readers Val} {p a}
    (step : Move p s a t) (silent : a.visible = none) : credit t < credit s := by
  classical
  have pending : (s.phase p).busy := by
    cases step with
    | invoke => cases silent
    | reply => cases silent
    | load ready => rw [ready]; trivial
    | store ready => rw [ready]; trivial
  rcases step.pending_or_reply pending with ⟨out, reply⟩ | ⟨_, _, spent⟩
  · rw [reply] at silent
    cases silent
  · unfold credit
    let others := (Finset.univ : Finset (Fin (m + readers))).erase p
    have same : (∑ q ∈ others, (t.phase q).instructionsLeft) =
        ∑ q ∈ others, (s.phase q).instructionsLeft := by
      apply Finset.sum_congr rfl
      intro q member
      rw [step.other_phase (Finset.ne_of_mem_erase member)]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ p),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ p)]
    change (∑ q ∈ others, (t.phase q).instructionsLeft) + (t.phase p).instructionsLeft <
      (∑ q ∈ others, (s.phase q).instructionsLeft) + (s.phase p).instructionsLeft
    rw [same]
    omega

/-- With finitely many ports, a silent suffix exhausts all outstanding
loads and stores. Observable events therefore occur arbitrarily late. -/
theorem InfiniteRun.visible_cofinal (run : InfiniteRun m readers Val) (lo : Nat) :
    ∃ i, lo ≤ i ∧ (run.label i).2.visible ≠ none := by
  by_contra! invisible
  have remaining (d : Nat) : credit (run.state (lo + d)) + d ≤ credit (run.state lo) := by
    induction d with
    | zero => simp
    | succ d ih =>
      have less := silent_step_decreases (run.step (lo + d)) (invisible _ (Nat.le_add_right ..))
      change credit (run.state (lo + d + 1)) + (d + 1) ≤ credit (run.state lo)
      omega
  have impossible := remaining (credit (run.state lo) + 1)
  omega

private def observeLabel (label : Label n Val) : Option (Event (Input Val) (Output Val)) :=
  label.2.visible

private theorem InfiniteRun.prefix_get? (run : InfiniteRun m readers Val) {n i : Nat}
    (within : i < n) : (run.prefixLabels n)[i]? = some (run.label i) := by
  have bounded : i < (run.prefixLabels n).length := by simpa [prefixLabels] using within
  rw [List.getElem?_eq_getElem bounded]
  simp [prefixLabels]

private theorem InfiniteRun.prefix_count (run : InfiniteRun m readers Val) (n i : Nat) (inRange : i ≤ n) :
    (IOA.Word.ofList (run.prefixLabels n)).count observeLabel i =
      (IOA.Word.ofStream run.label).count observeLabel i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [IOA.Word.count_succ, IOA.Word.count_succ, ih (by omega)]
    change _ + (if (((run.prefixLabels n)[i]?).bind observeLabel).isSome then 1 else 0) = _
    rw [run.prefix_get? (by omega)]
    rfl

private theorem InfiniteRun.count_length (run : InfiniteRun m readers Val) (i : Nat) :
    (IOA.Word.ofStream run.label).count observeLabel i = (visibleHistory (run.prefixLabels i)).length := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [IOA.Word.count_succ, ih, run.prefixLabels_succ]
    cases hv : (run.label i).2.visible <;>
      simp [IOA.Word.ofStream, observeLabel, visibleHistory, hv]

private theorem InfiniteRun.visible_event_in_packed (run : InfiniteRun m readers Val) (n : Nat)
    (j : Fin (visibleHistory (run.prefixLabels n)).length) :
    ((IOA.Word.ofStream run.label).filterMap observeLabel).get? j.val =
      some ((visibleHistory (run.prefixLabels n)).get j) := by
  let physical := IOA.Word.ofList (run.prefixLabels n)
  have selected : (physical.filterMap observeLabel).get? j.val =
      some ((visibleHistory (run.prefixLabels n)).get j) := by
    rw [IOA.Word.filterMap_ofList]
    exact List.getElem?_eq_getElem j.isLt
  obtain ⟨i, rank, value⟩ := (IOA.Word.filterMap_get?_iff ..).mp selected
  have bounded : i < n := by
    by_contra! outside
    have length : (run.prefixLabels n).length ≤ i := by simpa [prefixLabels] using outside
    change ((run.prefixLabels n)[i]?).bind observeLabel = some _ at value
    rw [List.getElem?_eq_none length] at value
    cases value
  apply (IOA.Word.filterMap_get?_iff ..).mpr
  refine ⟨i, (run.prefix_count n i bounded.le).symm.trans rank, ?_⟩
  change ((run.prefixLabels n)[i]?).bind observeLabel = some _ at value
  rw [run.prefix_get? bounded] at value
  exact value

/-- The packed infinite observable execution has a single linearization.
The proof uses finite prefix safety and requires no scheduling fairness. -/
theorem InfiniteRun.infinite_linearizable (run : InfiniteRun m readers Val) {initial : Val}
    (initialized : run.state 0 = State.start initial) :
    ∃ stream : Nat → Event (Input Val) (Output Val),
      (IOA.Word.ofStream run.label).filterMap observeLabel = IOA.Word.ofStream stream ∧
      Nonempty (InfiniteIntervalWitness transition initial stream) := by
  let physical := IOA.Word.ofStream run.label
  obtain ⟨stream, packed⟩ := IOA.Word.filterMap_infinite_of_cofinal physical observeLabel
    (fun lo => by
      obtain ⟨i, after, some⟩ := run.visible_cofinal lo
      refine ⟨i, after, ?_⟩
      cases h : (run.label i).2.visible
      · exact (some h).elim
      · simp [physical, IOA.Word.ofStream, observeLabel, h])
  refine ⟨stream, packed, ?_⟩
  apply infiniteIntervalWitness_of_prefixes
  intro n
  have nth : (physical.filterMap observeLabel).get? n = some (stream n) := by rw [packed]; rfl
  obtain ⟨i, rank, event⟩ := (IOA.Word.filterMap_get?_iff ..).mp nth
  let h := visibleHistory (run.prefixLabels i)
  have count : n = h.length := rank.symm.trans (run.count_length i)
  have same : h = streamPrefix stream n := by
    apply List.ext_get
    · simp [streamPrefix, count]
    · intro j left right
      have entry := run.visible_event_in_packed i ⟨j, left⟩
      change (physical.filterMap observeLabel).get? j = some (h.get ⟨j, left⟩) at entry
      rw [packed] at entry
      have found : stream j = h.get ⟨j, left⟩ := Option.some.inj entry
      simpa [streamPrefix, List.get_eq_getElem] using found.symm
  have finite := run.prefixRun i
  rw [initialized] at finite
  obtain ⟨points, witness⟩ := finite.finite_linearizable
  exact same ▸ ⟨points, witness⟩

end DistributedAlgorithms.SharedMemory.VitanyiAwerbuch
