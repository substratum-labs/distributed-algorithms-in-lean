import DistributedAlgorithms.SharedMemory.VitanyiAwerbuch.Provenance

namespace DistributedAlgorithms.SharedMemory.VitanyiAwerbuch

open AtomicHistory RegisterPrecedence

/-- Once the column has been sampled, its earlier record is a lower
bound. The chosen record of a new write exceeds that bound strictly. -/
def Floor (source : Fin n) (earlier diagonal : Record Val) : Phase n Val → Prop
  | .idle => True
  | .collect _ next best => source.val < next.val → earlier.atMost best
  | .propagate input _ item => earlier.atMost item ∧ ∀ v, input = .write v → earlier.before item
  | .reply out => earlier.atMost diagonal ∧ (out = .ack → earlier.before diagonal)

private theorem sample_floor {s : State m readers Val} {p q j : Fin (m + readers)}
    {earlier best : Record Val} (cell : earlier.atMost (s.cell p q))
    (sampled : q.val < j.val → earlier.atMost best) (readByNow : q.val ≤ j.val) :
    earlier.atMost (best.later (s.cell p j)) := by
  rcases Nat.lt_or_eq_of_le readByNow with passed | current
  · exact Record.atMost_trans (sampled passed) (best.left_atMost_later _)
  · rw [← Fin.ext current]
    exact Record.atMost_trans cell (best.right_atMost_later _)

theorem Move.floor {s t : State m readers Val} {actor a p source earlier}
    (move : Move actor s a t)
    (column : ColumnOK p (s.phase p) (s.column p))
    (cell : earlier.atMost (s.cell p source))
    (floor : Floor source earlier (s.cell p p) (s.phase p)) :
    Floor source earlier (t.cell p p) (t.phase p) := by
  by_cases different : p ≠ actor
  · rw [move.other_column different, move.other_phase different]
    exact floor
  · have same := not_ne_iff.mp different
    subst actor
    cases move with
    | invoke =>
      simp [Floor]
    | reply =>
      simp [Floor]
    | load ready =>
      rename_i input j best
      rw [ready] at floor
      simp only [Function.update_self, State.afterLoad]
      split
      · intro sampled
        exact sample_floor cell floor (Nat.le_of_lt_succ sampled)
      · rename_i last
        have reach : source.val ≤ j.val := by have := source.isLt; omega
        have chosen := sample_floor cell floor reach
        refine ⟨Record.atMost_trans chosen (selected_atLeast ..), ?_⟩
        intro v isWrite
        subst input
        exact selected_write_fresh p _ earlier v chosen
    | store ready =>
      rename_i input i item
      rw [ready] at floor column
      simp only [Function.update_self, State.afterStore]
      split
      · exact floor
      · rename_i last
        have diag : Function.update s.cell i (Function.update (s.cell i) p item) p p = item := by
          obtain ⟨old, _, rows⟩ := column
          by_cases same : p = i
          · subst i
            simp
          · have earlierRow : p.val < i.val := by
              have bound := p.isLt
              have different : p.val ≠ i.val := fun equal => same (Fin.ext equal)
              omega
            simpa [State.column, same, earlierRow] using rows p
        obtain ⟨bound, strict⟩ := floor
        simp only [Floor, diag]
        refine ⟨bound, ?_⟩
        intro ack
        cases input with
        | read => cases ack
        | write v => exact strict v rfl

theorem Run.floor {s t : State m readers Val} {word} (run : Run s word t)
    (columns : ∀ q, ColumnOK q (s.phase q) (s.column q))
    {p source : Fin (m + readers)} {earlier : Record Val}
    (cell : earlier.atMost (s.cell p source))
    (floor : Floor source earlier (s.cell p p) (s.phase p)) :
    Floor source earlier (t.cell p p) (t.phase p) := by
  induction run with
  | nil => exact floor
  | cons move _ ih =>
    exact ih (fun q => move.column_ok (columns q))
      (Record.atMost_trans cell (move.cell_monotone (columns _) p source))
      (move.floor (columns p) cell floor)

private theorem invoke_floor {s t : State m readers Val} {p source : Fin (m + readers)}
    {key : Key} {input : Input Val} (called : Move p s (.external (.invoke key input)) t)
    (earlier : Record Val) : (∀ row col, t.cell row col = s.cell row col) ∧
      Floor source earlier (t.cell p p) (t.phase p) := by
  cases called
  refine ⟨fun _ _ => rfl, ?_⟩
  simp [Floor]

/-- If the first response occurs before the second invocation, the
second response's tag cannot be smaller. It is strictly greater when the
second operation is a write. The records are the actual reply pre-states. -/
theorem completed_tag_real_time
    {s replied start called done finish : State m readers Val} {gap body}
    {p q : Fin (m + readers)} {firstKey secondKey : Key}
    {firstOutput secondOutput : Output Val} {secondInput : Input Val}
    (first : Move p s (.external (.respond firstKey firstOutput)) replied)
    (wait : Run replied gap start)
    (invoke : Move q start (.external (.invoke secondKey secondInput)) called)
    (during : Run called body done)
    (second : Move q done (.external (.respond secondKey secondOutput)) finish)
    (columns : ∀ r, ColumnOK r (s.phase r) (s.column r)) :
    (s.cell p p).atMost (done.cell q q) ∧
      (secondOutput = .ack → (s.cell p p).before (done.cell q q)) := by
  have reply := first.reply_uses_diagonal
  have restored := columns p
  rw [reply.2.1] at restored
  have atFirst : (s.cell p p).atMost (replied.cell q p) := by
    have equal : s.cell q p = s.cell p p := restored q
    rw [reply.2.2, equal]
    exact Record.atMost_refl _
  have firstColumns := fun r => first.column_ok (columns r)
  have afterCall := invoke_floor (source := p) invoke (s.cell p p)
  have cell : (s.cell p p).atMost (called.cell q p) := by
    rw [afterCall.1]
    exact Record.atMost_trans atFirst (wait.cell_monotone firstColumns q p)
  have runColumns := fun r => invoke.column_ok (wait.column_ok r (firstColumns r))
  have result := during.floor runColumns cell afterCall.2
  rw [second.reply_uses_diagonal.2.1] at result
  exact result

/-- The exact intermediate states of a witnessed finite execution. Row
and column accesses retain their real position, including silent steps. -/
structure Positions {m readers : Nat} {Val : Type} (start finish : State m readers Val)
    (word : List (Label (m + readers) Val)) where
  state : Nat → State m readers Val
  first : state 0 = start
  last : state word.length = finish
  step : ∀ i (within : i < word.length),
    Move (word[i]'within).1 (state i) (word[i]'within).2 (state (i + 1))

theorem Run.positions {s t : State m readers Val} {word} (run : Run s word t) :
    Nonempty (Positions s t word) := by
  induction run with
  | nil s => exact ⟨⟨fun _ => s, rfl, rfl, fun i within => (Nat.not_lt_zero i within).elim⟩⟩
  | @cons q s a mid rest t move tail ih =>
    obtain ⟨later⟩ := ih
    let state : Nat → State m readers Val
      | 0 => s
      | i + 1 => later.state i
    refine ⟨⟨state, rfl, later.last, ?_⟩⟩
    intro i within
    cases i with
    | zero =>
      change Move q s a (later.state 0)
      rw [later.first]
      exact move
    | succ j => exact later.step j (Nat.lt_of_succ_lt_succ within)

private theorem Positions.run_length {s t : State m readers Val} {word}
    (trace : Positions s t word) (length lo : Nat) (bounds : lo + length ≤ word.length) :
    ∃ labels, Run (trace.state lo) labels (trace.state (lo + length)) := by
  induction length generalizing lo with
  | zero =>
    rw [Nat.add_zero]
    exact ⟨[], .nil _⟩
  | succ n ih =>
    have inside : lo < word.length := by omega
    obtain ⟨rest, run⟩ := ih (lo + 1) (by omega)
    have followed := Run.cons (trace.step lo inside) run
    have endpoint : lo + 1 + n = lo + (n + 1) := by omega
    rw [endpoint] at followed
    exact ⟨_, followed⟩

theorem Positions.segment {s t : State m readers Val} {word} (trace : Positions s t word)
    (lo hi : Nat) (order : lo ≤ hi) (bounded : hi ≤ word.length) :
    ∃ labels, Run (trace.state lo) labels (trace.state hi) := by
  have equal := Nat.add_sub_of_le order
  have segment := trace.run_length (hi - lo) lo (by omega)
  simpa [equal] using segment

theorem Positions.columns {initial : Val} {t : State m readers Val} {word}
    (trace : Positions (State.start initial) t word)
    (i : Nat) (bounded : i ≤ word.length) (p : Fin (m + readers)) :
    ColumnOK p ((trace.state i).phase p) ((trace.state i).column p) := by
  obtain ⟨labels, run⟩ := trace.segment 0 i (Nat.zero_le _) bounded
  apply run.column_ok
  rw [trace.first]
  exact start_column_ok initial p

/-- The real-time tag bound expressed directly at three positions in an
actual physical execution. Silent steps remain inside the two segments. -/
theorem Positions.tag_real_time {initial : Val} {t : State m readers Val} {word}
    (trace : Positions (State.start initial) t word)
    {first invoked second : Nat} (responseBeforeCall : first < invoked)
    (callBeforeReply : invoked < second) (inRange : second < word.length)
    {firstKey secondKey : Key} {firstOut secondOut : Output Val} {input : Input Val}
    (firstReply : (word[first]'(by omega)).2 = .external (.respond firstKey firstOut))
    (laterInvoke : (word[invoked]'(by omega)).2 = .external (.invoke secondKey input))
    (laterReply : (word[second]'inRange).2 = .external (.respond secondKey secondOut)) :
    let p := (word[first]'(by omega)).1
    let q := (word[second]'inRange).1
    (word[invoked]'(by omega)).1 = q →
      ((trace.state first).cell p p).atMost ((trace.state second).cell q q) ∧
        (secondOut = .ack → ((trace.state first).cell p p).before ((trace.state second).cell q q)) := by
  dsimp
  intro same
  have firstStep := trace.step first (by omega)
  have call := trace.step invoked (by omega)
  have laterStep := trace.step second inRange
  rw [firstReply] at firstStep
  rw [laterInvoke, same] at call
  rw [laterReply] at laterStep
  obtain ⟨gap, wait⟩ := trace.segment (first + 1) invoked (by omega) (by omega)
  obtain ⟨body, during⟩ := trace.segment (invoked + 1) second (by omega) (by omega)
  exact completed_tag_real_time firstStep wait call during laterStep
    (trace.columns first (by omega))

def Positions.mints {s t : State m readers Val} {word}
    (trace : Positions s t word) : Nat → List (Mint Val)
  | 0 => []
  | i + 1 =>
    if h : i < word.length then
      addMint (trace.state i) (word[i]'h).1 (word[i]'h).2 (trace.mints i)
    else trace.mints i

structure AtPosition {s t : State m readers Val} {word}
    (trace : Positions s t word) (i : Nat) : Prop where
  provenance : (trace.state i).Provenance (trace.mints i)
  mintAudit : MintAudit (trace.state i) (trace.mints i)
  uniqueKeys : ((trace.mints i).map Prod.fst).Nodup
  serial : SerialBound (trace.state i) (trace.mints i)
  calls : SourceAudit (trace.state i) (trace.mints i) (actualCalls (word.take i))
  replies : ∀ q, ReplyEvidence m q ((trace.state i).key q) ((trace.state i).cell q q)
    (trace.mints i) ((trace.state i).phase q)

theorem Positions.audit {initial : Val} {t : State m readers Val} {word}
    (trace : Positions (State.start initial) t word) (i : Nat) (bounded : i ≤ word.length) :
    AtPosition trace i := by
  induction i with
  | zero =>
    have empty : SourceAudit (State.start (m := m) (readers := readers) initial) [] [] := by
      constructor
      · simp
      · simp [State.start, Phase.callInput]
    constructor
    · change (trace.state 0).Provenance []
      rw [trace.first]
      exact State.start_provenance initial
    · change MintAudit (trace.state 0) []
      rw [trace.first]
      exact start_mint_audit initial
    · simp [Positions.mints]
    · simp [Positions.mints, SerialBound]
    · change SourceAudit (trace.state 0) [] []
      rw [trace.first]
      exact empty
    · intro q
      rw [trace.first]
      trivial
  | succ i ih =>
    have within : i < word.length := by omega
    have prev := ih (by omega)
    have step := trace.step i within
    have columns := trace.columns i (by omega)
    have next : trace.mints (i + 1) =
        addMint (trace.state i) (word[i]'within).1 (word[i]'within).2 (trace.mints i) := by
      simp only [Positions.mints, dite_eq_left within]
    constructor
    · rw [next]
      exact step.provenance prev.provenance
    · rw [next]
      exact step.mint_audit columns prev.mintAudit
    · rw [next]
      unfold addMint
      split
      · exact prev.uniqueKeys
      · rename_i mint fired
        exact List.nodup_cons.mpr ⟨step.mint_key_not_seen prev.serial fired, prev.uniqueKeys⟩
    · rw [next]
      exact step.serial_bound prev.serial
    · rw [next, List.take_succ_eq_append_getElem within]
      simpa only [actualCalls, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] using step.write_source prev.calls
    · rw [next]
      exact step.reply_evidence columns prev.replies

theorem Positions.mints_increasing {s t : State m readers Val} {word}
    (trace : Positions s t word) {i j : Nat} (ordered : i ≤ j) {mint : Mint Val}
    (appeared : mint ∈ trace.mints i) : mint ∈ trace.mints j := by
  induction ordered with
  | refl => exact appeared
  | @step j le ih =>
    by_cases h : j < word.length
    · simp only [Positions.mints, dite_eq_left h]
      exact addMint_includes _ _ _ _ _ ih
    · simpa only [Positions.mints, dite_eq_right h] using ih

theorem Positions.initial_eq {s t : State m readers Val} {word}
    (trace : Positions s t word) (i : Nat) (bounded : i ≤ word.length) :
    (trace.state i).initial = s.initial := by
  induction i with
  | zero => rw [trace.first]
  | succ i ih => exact (trace.step i bounded).initial_eq.trans (ih (by omega))

theorem Positions.reply_origin {initial : Val} {t : State m readers Val} {word}
    (trace : Positions (State.start initial) t word) (i : Nat) (within : i < word.length)
    {key : Key} {out : Output Val} (responded : (word[i]'within).2 = .external (.respond key out)) :
    let p := (word[i]'within).1
    let r := (trace.state i).cell p p
    (out = .ack ∧ (key, r) ∈ trace.mints word.length) ∨
      ∃ value, out = .value value ∧ r.value = value ∧ Known initial (trace.mints word.length) r := by
  dsimp only
  have step := trace.step i within
  have valid := trace.audit i within.le
  rw [responded] at step
  rcases step.reply_origin (valid.replies _) valid.provenance with written | ⟨v, output, value, origin⟩
  · exact Or.inl ⟨written.1, trace.mints_increasing within.le written.2⟩
  · have original : (trace.state i).initial = initial := trace.initial_eq i within.le
    rw [original] at origin
    exact Or.inr ⟨v, output, value, origin.mono (fun _ => trace.mints_increasing within.le)⟩

end DistributedAlgorithms.SharedMemory.VitanyiAwerbuch
