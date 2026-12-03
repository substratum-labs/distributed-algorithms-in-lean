import DistributedAlgorithms.SharedMemory.VitanyiAwerbuch.Model

namespace DistributedAlgorithms.SharedMemory.VitanyiAwerbuch

open AtomicHistory RegisterPrecedence

abbrev Mint (Val : Type) := Key × Record Val

/-- A new record is issued only by the last load of a write. This event
is recovered from the primitive action and its actual pre-state. -/
def mintAt (s : State m readers Val) (p : Fin (m + readers)) (a : Access (m + readers) Val) :
    Option (Mint Val) :=
  match a, s.phase p with
  | .load _ j item, .collect (.write v) _ best =>
      if j.val + 1 < m + readers then none
      else some (s.key p, selected p (.write v) (best.later item))
  | _, _ => none

def addMint (s : State m readers Val) (p : Fin (m + readers)) (a : Access (m + readers) Val)
    (log : List (Mint Val)) : List (Mint Val) :=
  match mintAt s p a with
  | none => log
  | some mint => mint :: log

inductive LoggedRun {m readers : Nat} {Val : Type} :
    State m readers Val → List (Mint Val) → List (Label (m + readers) Val) →
    State m readers Val → List (Mint Val) → Prop where
  | nil (s) (log) : LoggedRun s log [] s log
  | cons (move : Move p s a mid)
      (tail : LoggedRun mid (addMint s p a before) rest t after) :
      LoggedRun s before ((p, a) :: rest) t after

theorem Run.withLog {s t : State m readers Val} {word} (run : Run s word t)
    (before : List (Mint Val)) : ∃ after, LoggedRun s before word t after := by
  induction run generalizing before with
  | nil => exact ⟨before, .nil _ _⟩
  | cons move _ ih =>
    obtain ⟨after, logged⟩ := ih _
    exact ⟨after, .cons move logged⟩

def Known (initial : Val) (log : List (Mint Val)) (record : Record Val) : Prop :=
  record = .phantom initial ∨ ∃ key, (key, record) ∈ log

def Phase.known (initial : Val) (log : List (Mint Val)) : Phase n Val → Prop
  | .collect _ _ best | .propagate _ _ best => Known initial log best
  | .idle | .reply _ => True

structure State.Provenance (s : State m readers Val) (log : List (Mint Val)) : Prop where
  cell : ∀ row col, Known s.initial log (s.cell row col)
  localPhase : ∀ p, (s.phase p).known s.initial log

theorem Known.mono {initial : Val} {before after : List (Mint Val)} {r : Record Val}
    (old : Known initial before r) (includes : ∀ w ∈ before, w ∈ after) :
    Known initial after r := by
  rcases old with initialValue | ⟨key, present⟩
  · exact Or.inl initialValue
  · exact Or.inr ⟨key, includes _ present⟩

theorem Phase.known_mono {initial : Val} {before after : List (Mint Val)} {phase : Phase n Val}
    (old : phase.known initial before) (includes : ∀ w ∈ before, w ∈ after) :
    phase.known initial after := by
  cases phase with
  | idle | reply => trivial
  | collect | propagate => exact Known.mono old includes

theorem Known.later {initial : Val} {log : List (Mint Val)} {a b : Record Val}
    (left : Known initial log a) (right : Known initial log b) : Known initial log (a.later b) := by
  unfold Record.later
  split
  · exact right
  · exact left

theorem addMint_includes (s : State m readers Val) (p : Fin (m + readers))
    (a : Access (m + readers) Val) (log : List (Mint Val)) :
    ∀ w ∈ log, w ∈ addMint s p a log := by
  intro w present
  unfold addMint
  split
  · exact present
  · exact List.mem_cons_of_mem _ present

theorem Move.initial_eq {s t : State m readers Val} {p a} (move : Move p s a t) :
    t.initial = s.initial := by cases move <;> rfl

theorem State.start_provenance (initial : Val) : (State.start (m := m) (readers := readers) initial).Provenance [] where
  cell _ _ := Or.inl rfl
  localPhase _ := trivial

theorem Move.store_has_origin {s t : State m readers Val} {p row col item}
    (move : Move p s (.store row col item) t) {log} (known : s.Provenance log) :
    Known s.initial log item := by
  cases move with
  | store ready =>
    have localKnown := known.localPhase p
    rw [ready] at localKnown
    exact localKnown

theorem Move.provenance {s t : State m readers Val} {p a} (move : Move p s a t)
    {log} (known : s.Provenance log) : t.Provenance (addMint s p a log) := by
  have sameInitial := move.initial_eq
  have includes := addMint_includes s p a log
  constructor
  · intro row col
    rw [sameInitial]
    cases move with
    | invoke | load | reply => exact Known.mono (known.cell row col) includes
    | store ready =>
      rename_i input i item
      by_cases sameRow : row = i
      · subst row
        by_cases sameCol : col = p
        · subst col
          have active := known.localPhase p
          rw [ready] at active
          simpa only [Function.update_self] using Known.mono active includes
        · simpa [sameCol] using Known.mono (known.cell i col) includes
      · simpa [sameRow] using Known.mono (known.cell row col) includes
  · intro q
    rw [sameInitial]
    by_cases other : q ≠ p
    · rw [move.other_phase other]
      exact Phase.known_mono (known.localPhase q) includes
    · have same := not_ne_iff.mp other
      subst q
      cases move with
      | invoke idle role =>
        simp only [Function.update_self, Phase.known]
        exact Or.inl rfl
      | reply ready =>
        simp [Phase.known]
      | store ready =>
        have active := known.localPhase p
        rw [ready] at active
        simp only [Function.update_self, State.afterStore]
        split
        · exact Known.mono active includes
        · trivial
      | load ready =>
        rename_i input j best
        have active := known.localPhase p
        rw [ready] at active
        have sampled : Known s.initial log (best.later (s.cell p j)) :=
          Known.later active (known.cell p j)
        simp only [Function.update_self, State.afterLoad]
        split
        · exact Known.mono sampled includes
        · rename_i last
          cases input with
          | read => exact Known.mono sampled includes
          | write v =>
            simp only [Phase.known, addMint, mintAt, ready, ite_eq_right last]
            exact Or.inr ⟨s.key p, List.mem_cons_self⟩

theorem LoggedRun.provenance {s t : State m readers Val} {word before after}
    (run : LoggedRun s before word t after) (known : s.Provenance before) :
    t.Provenance after := by
  induction run with
  | nil => exact known
  | cons move tail ih => exact ih (move.provenance known)

/-- If a write record is absent from its writer's diagonal, it can only
be the writer's current record being propagated. -/
def Tracks (s : State m readers Val) (p : Fin (m + readers)) (r : Record Val) : Prop :=
  r.atMost (s.cell p p) ∨ ∃ v j, s.phase p = .propagate (.write v) j r

def TracksAll (s : State m readers Val) (log : List (Mint Val)) : Prop :=
  ∀ mint ∈ log, ∀ p : Fin (m + readers), mint.2.writer = p.val → Tracks s p mint.2

private theorem pending_tracks {s t : State m readers Val} {p a v j item}
    (move : Move p s a t) (pending : s.phase p = .propagate (.write v) j item)
    (valid : ColumnOK p (s.phase p) (s.column p)) : Tracks t p item := by
  cases move with
  | invoke idle role => rw [idle] at pending; cases pending
  | load ready => rw [ready] at pending; cases pending
  | reply ready => rw [ready] at pending; cases pending
  | store ready =>
    rw [ready] at pending
    cases pending
    rw [ready] at valid
    obtain ⟨old, le, column⟩ := valid
    unfold Tracks
    simp only [Function.update_self, State.afterStore]
    by_cases more : j.val + 1 < m + readers
    · rw [dite_eq_left more]
      exact Or.inr ⟨v, _, rfl⟩
    · apply Or.inl
      by_cases same : p = j
      · subst j
        simpa using item.atMost_refl
      · have earlier : p.val < j.val := by
          have bound := p.isLt
          have different : p.val ≠ j.val := fun equal => same (Fin.ext equal)
          omega
        have diagonal : s.cell p p = item := by
          simpa [State.column, earlier] using column p
        simpa [same, diagonal] using item.atMost_refl

theorem Move.tracks_old {s t : State m readers Val} {actor a q r}
    (move : Move actor s a t)
    (columns : ∀ p, ColumnOK p (s.phase p) (s.column p))
    (old : Tracks s q r) : Tracks t q r := by
  rcases old with seen | ⟨v, j, pending⟩
  · exact Or.inl (Record.atMost_trans seen (move.cell_monotone (columns _) q q))
  · by_cases same : q = actor
    · subst q
      exact pending_tracks move pending (columns _)
    · exact Or.inr ⟨v, j, (move.other_phase same).trans pending⟩

theorem Move.mint_details {s t : State m readers Val} {p a mint}
    (move : Move p s a t) (issued : mintAt s p a = some mint) :
    ∃ v j best,
      s.phase p = .collect (.write v) j best ∧
      ¬ j.val + 1 < m + readers ∧
      mint = (s.key p, selected p (.write v) (best.later (s.cell p j))) ∧
      t.phase p = .propagate (.write v) ⟨0, Nat.zero_lt_of_lt p.isLt⟩ mint.2 := by
  cases move with
  | invoke | reply | store => simp [mintAt] at issued
  | load ready =>
    rename_i input j best
    cases input with
    | read => simp [mintAt, ready] at issued
    | write v =>
      by_cases more : j.val + 1 < m + readers
      · simp [mintAt, ready, more] at issued
      · simp [mintAt, ready, more] at issued
        subst mint
        refine ⟨v, j, best, ready, more, rfl, ?_⟩
        simp [State.afterLoad, more]

theorem Move.mint_identity {s t : State m readers Val} {p a mint}
    (move : Move p s a t) (issued : mintAt s p a = some mint) :
    mint.1 = s.key p ∧ mint.2.writer = p.val ∧ 0 < mint.2.stamp := by
  obtain ⟨v, j, best, _, _, rfl, _⟩ := move.mint_details issued
  exact ⟨rfl, rfl, Nat.zero_lt_succ _⟩

/-- Older tags of the same writer precede the new tag strictly, even when
other processes copy earlier writes into their own columns. -/
theorem Move.mint_newer {s t : State m readers Val} {p a mint old}
    (move : Move p s a t) (issued : mintAt s p a = some mint)
    (valid : ColumnOK p (s.phase p) (s.column p))
    (tracks : Tracks s p old) : old.before mint.2 := by
  obtain ⟨v, j, best, ready, last, rfl, _⟩ := move.mint_details issued
  unfold Tracks at tracks
  rw [ready] at valid tracks
  obtain ⟨_, scanned⟩ := valid
  have diagonalSeen : (s.cell p p).atMost (best.later (s.cell p j)) := by
    have reach : p.val ≤ j.val := by have := p.isLt; omega
    rcases Nat.lt_or_eq_of_le reach with earlier | same
    · exact Record.atMost_trans (scanned earlier) (best.left_atMost_later _)
    · rw [← Fin.ext same]
      exact best.right_atMost_later _
  rcases tracks with oldBound | ⟨_, _, impossible⟩
  · exact selected_write_fresh p _ old v (Record.atMost_trans oldBound diagonalSeen)
  · cases impossible

structure MintAudit (s : State m readers Val) (log : List (Mint Val)) : Prop where
  tracks : TracksAll s log
  own : ∀ mint ∈ log, mint.2.writer = mint.1.process ∧ 0 < mint.2.stamp
  distinct : (log.map (fun mint => mint.2.tag)).Nodup

theorem start_mint_audit (initial : Val) : MintAudit (State.start (m := m) (readers := readers) initial) [] := by
  constructor <;> simp [TracksAll]

theorem Move.mint_audit {s t : State m readers Val} {p a} (move : Move p s a t)
    (columns : ∀ q, ColumnOK q (s.phase q) (s.column q))
    {log} (audit : MintAudit s log) : MintAudit t (addMint s p a log) := by
  have older : TracksAll t log := fun mint present q writer =>
    move.tracks_old columns (audit.tracks mint present q writer)
  unfold addMint
  split
  · exact ⟨older, audit.own, audit.distinct⟩
  · rename_i mint created
    obtain ⟨key, writer, positive⟩ := move.mint_identity created
    obtain ⟨v, j, best, ready, last, selectedEq, updated⟩ := move.mint_details created
    constructor
    · intro w present q identity
      rcases List.mem_cons.mp present with equal | listed
      · subst w
        have same : q = p := Fin.ext (identity.symm.trans writer)
        subst q
        exact Or.inr ⟨v, _, updated⟩
      · exact older w listed q identity
    · intro w present
      rcases List.mem_cons.mp present with equal | listed
      · subst w
        exact ⟨writer.trans (congrArg Key.process key).symm, positive⟩
      · exact audit.own w listed
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, audit.distinct⟩
      intro present
      obtain ⟨w, listed, sameTag⟩ := List.mem_map.mp present
      have sameWriter := congrArg Prod.snd sameTag
      have sameStamp := congrArg Prod.fst sameTag
      have strict := move.mint_newer created (columns p)
        (audit.tracks w listed p (sameWriter.trans writer))
      unfold Record.before at strict
      simp only [Record.tag] at sameWriter sameStamp
      omega

theorem LoggedRun.mint_audit {s t : State m readers Val} {word before after}
    (run : LoggedRun s before word t after) (audit : MintAudit s before)
    (columns : ∀ p, ColumnOK p (s.phase p) (s.column p)) : MintAudit t after := by
  induction run with
  | nil => exact audit
  | cons move tail ih =>
    exact ih (move.mint_audit columns audit) (fun p => move.column_ok (columns p))

theorem Move.other_serial {s t : State m readers Val} {a : Access (m + readers) Val}
    {p q : Fin (m + readers)} (move : Move p s a t) (other : q ≠ p) :
    t.serial q = s.serial q := by
  cases move <;> simp [Function.update_of_ne other]

theorem Move.other_key {s t : State m readers Val} {a : Access (m + readers) Val}
    {p q : Fin (m + readers)} (move : Move p s a t) (other : q ≠ p) :
    t.key q = s.key q := by simp [State.key, move.other_serial other]

theorem Move.reply_uses_diagonal {s t : State m readers Val} {p k out}
    (move : Move p s (.external (.respond k out)) t) :
    k = s.key p ∧ s.phase p = .reply out ∧ t.cell = s.cell := by
  cases move with
  | reply ready => exact ⟨rfl, ready, rfl⟩

private theorem diagonal_after_final_store {s : State m readers Val}
    {p i : Fin (m + readers)} {item : Record Val} {input : Input Val}
    (valid : ColumnOK p (.propagate input i item) (s.column p))
    (last : ¬ i.val + 1 < m + readers) :
    Function.update s.cell i (Function.update (s.cell i) p item) p p = item := by
  obtain ⟨old, _, rows⟩ := valid
  by_cases same : p = i
  · subst i
    simp
  · have earlier : p.val < i.val := by
      have bound := p.isLt
      have different : p.val ≠ i.val := fun equal => same (Fin.ext equal)
      omega
    simpa [State.column, same, earlier] using rows p

/-- The ready-to-reply phase retains its propagated record in the
diagonal. A write's record is present under its actual port and serial. -/
def ReplyEvidence (m : Nat) (p : Fin n) (k : Key) (diagonal : Record Val)
    (log : List (Mint Val)) : Phase n Val → Prop
  | .idle => True
  | .collect input _ _ => allowed m p input
  | .propagate .read _ _ => allowed m p (.read : Input Val)
  | .propagate (.write value) _ item =>
      allowed m p (.write value) ∧ (k, item) ∈ log ∧ item.value = value
  | .reply (.value value) => allowed m p (.read : Input Val) ∧ diagonal.value = value
  | .reply .ack => p.val < m ∧ (k, diagonal) ∈ log

theorem ReplyEvidence.mono {m : Nat} {p : Fin n} {k : Key} {diagonal : Record Val}
    {before after : List (Mint Val)} {phase : Phase n Val}
    (old : ReplyEvidence m p k diagonal before phase)
    (includes : ∀ mint ∈ before, mint ∈ after) :
    ReplyEvidence m p k diagonal after phase := by
  cases phase with
  | idle | collect => exact old
  | propagate input next item =>
    cases input with
    | read => exact old
    | write value => exact ⟨old.1, includes _ old.2.1, old.2.2⟩
  | reply out =>
    cases out with
    | value => exact old
    | ack => exact ⟨old.1, includes _ old.2⟩

theorem Move.reply_evidence {s t : State m readers Val} {p a}
    (move : Move p s a t) (columns : ∀ q, ColumnOK q (s.phase q) (s.column q))
    {log} (before : ∀ q, ReplyEvidence m q (s.key q) (s.cell q q) log (s.phase q)) :
    ∀ q, ReplyEvidence m q (t.key q) (t.cell q q) (addMint s p a log) (t.phase q) := by
  intro q
  have includes := addMint_includes s p a log
  by_cases other : q ≠ p
  · rw [move.other_key other, move.other_column other, move.other_phase other]
    exact ReplyEvidence.mono (before q) includes
  · have same := not_ne_iff.mp other
    subst q
    have lastEvidence := before p
    have valid := columns p
    cases move with
    | invoke idle role =>
      simpa only [Function.update_self, ReplyEvidence] using role
    | reply ready =>
      simp [ReplyEvidence]
    | load ready =>
      rename_i input j best
      rw [ready] at lastEvidence
      simp only [Function.update_self, State.afterLoad]
      split
      · exact lastEvidence
      · rename_i last
        cases input with
        | read => exact lastEvidence
        | write value =>
          simp only [ReplyEvidence, addMint, mintAt, ready, ite_eq_right last]
          exact ⟨lastEvidence, List.mem_cons_self, rfl⟩
    | store ready =>
      rename_i input i item
      rw [ready] at lastEvidence valid
      simp only [Function.update_self, State.afterStore]
      split
      · cases input with
        | read => exact lastEvidence
        | write value => exact ⟨lastEvidence.1, includes _ lastEvidence.2.1, lastEvidence.2.2⟩
      · rename_i last
        have restored := diagonal_after_final_store valid last
        cases input with
        | read =>
          change p.val ≥ m ∧ _ = item.value
          simp only [restored, and_true]
          exact lastEvidence
        | write value =>
          change p.val < m ∧ (_, _) ∈ _
          simp only [restored]
          exact ⟨lastEvidence.1, includes _ lastEvidence.2.1⟩

theorem LoggedRun.reply_evidence {s t : State m readers Val} {word before after}
    (run : LoggedRun s before word t after)
    (evidence : ∀ p, ReplyEvidence m p (s.key p) (s.cell p p) before (s.phase p))
    (columns : ∀ p, ColumnOK p (s.phase p) (s.column p)) :
    ∀ p, ReplyEvidence m p (t.key p) (t.cell p p) after (t.phase p) := by
  induction run with
  | nil => exact evidence
  | cons move tail ih =>
    exact ih (move.reply_evidence columns evidence) (fun p => move.column_ok (columns p))

/-- A returned read value is the payload of its actual diagonal record.
A write acknowledgement is backed by the unique created tag for that key. -/
theorem Move.reply_origin {s t : State m readers Val} {p k out}
    (move : Move p s (.external (.respond k out)) t) {log}
    (evidence : ReplyEvidence m p (s.key p) (s.cell p p) log (s.phase p))
    (known : s.Provenance log) :
    (out = .ack ∧ (k, s.cell p p) ∈ log) ∨
      ∃ value, out = .value value ∧ (s.cell p p).value = value ∧ Known s.initial log (s.cell p p) := by
  obtain ⟨key, ready, _⟩ := move.reply_uses_diagonal
  rw [ready] at evidence
  cases out with
  | ack => exact Or.inl ⟨rfl, key.symm ▸ evidence.2⟩
  | value v => exact Or.inr ⟨v, rfl, evidence.2, known.cell p p⟩

def Phase.hasMint : Phase n Val → Prop
  | .propagate (.write _) _ _ | .reply .ack => True
  | _ => False

def SerialBound (s : State m readers Val) (log : List (Mint Val)) : Prop :=
  ∀ w ∈ log, ∀ p : Fin (m + readers), w.1.process = p.val →
    w.1.id < s.serial p ∨ (w.1.id = s.serial p ∧ (s.phase p).hasMint)

private theorem Move.serial_nondecreasing {s t : State m readers Val} {p a q}
    (move : Move p s a t) : s.serial q ≤ t.serial q := by
  by_cases other : q ≠ p
  · rw [move.other_serial other]
  · have same := not_ne_iff.mp other
    subst q
    cases move <;> simp

theorem Move.old_serial_bound {s t : State m readers Val} {p a}
    (move : Move p s a t) {log} (bound : SerialBound s log) : SerialBound t log := by
  intro w member q own
  rcases bound w member q own with earlier | ⟨current, minted⟩
  · exact Or.inl (earlier.trans_le move.serial_nondecreasing)
  · by_cases other : q ≠ p
    · rw [move.other_serial other, move.other_phase other]
      exact Or.inr ⟨current, minted⟩
    · have same := not_ne_iff.mp other
      subst q
      cases move with
      | invoke idle _ => rw [idle] at minted; contradiction
      | load ready => rw [ready] at minted; contradiction
      | reply ready =>
        apply Or.inl
        simp only [Function.update_self, current, Nat.lt_add_one]
      | store ready =>
        rename_i input i item
        rw [ready] at minted
        cases input with
        | read => contradiction
        | write v =>
          apply Or.inr
          refine ⟨current, ?_⟩
          simp only [Function.update_self, State.afterStore]
          split <;> trivial

theorem Move.mint_key_not_seen {s t : State m readers Val} {p a mint} (move : Move p s a t)
    {log} (bound : SerialBound s log) (fired : mintAt s p a = some mint) :
    mint.1 ∉ log.map Prod.fst := by
  intro present
  obtain ⟨w, member, same⟩ := List.mem_map.mp present
  obtain ⟨key, _, _⟩ := move.mint_identity fired
  have sameKey := same.trans key
  have old := bound w member p (congrArg Key.process sameKey)
  have current : w.1.id = s.serial p := congrArg Key.id sameKey
  rcases old with earlier | ⟨_, minted⟩
  · omega
  · cases move with
    | invoke | reply | store => simp [mintAt] at fired
    | load ready =>
      rw [ready] at minted
      contradiction

theorem Move.serial_bound {s t : State m readers Val} {p a} (move : Move p s a t)
    {log} (bound : SerialBound s log) : SerialBound t (addMint s p a log) := by
  have old := move.old_serial_bound bound
  unfold addMint
  split
  · exact old
  · rename_i mint fired
    intro w member q owner
    rcases List.mem_cons.mp member with rfl | remaining
    · obtain ⟨key, _, _⟩ := move.mint_identity fired
      have same : q = p := Fin.ext (owner.symm.trans (congrArg Key.process key))
      subst q
      have identity := congrArg Key.id key
      apply Or.inr
      cases move with
      | invoke | reply | store => simp [mintAt] at fired
      | load ready =>
        rename_i input j best
        cases input with
        | read => simp [mintAt, ready] at fired
        | write v =>
          by_cases more : j.val + 1 < m + readers
          · simp [mintAt, ready, more] at fired
          · refine ⟨identity, ?_⟩
            simp [State.afterLoad, more, Phase.hasMint]
    · exact old w remaining q owner

/-- Each write key generates at most one record along any initialized
execution, regardless of subsequent copies of that record. -/
theorem LoggedRun.mint_keys_nodup {s t : State m readers Val} {word before after}
    (run : LoggedRun s before word t after) (bound : SerialBound s before)
    (initialUnique : (before.map Prod.fst).Nodup) :
    (after.map Prod.fst).Nodup := by
  induction run with
  | nil => exact initialUnique
  | cons move tail ih =>
    apply ih (move.serial_bound bound)
    unfold addMint
    split
    · exact initialUnique
    · rename_i mint fired
      exact List.nodup_cons.mpr ⟨move.mint_key_not_seen bound fired, initialUnique⟩

def Access.call : Access n Val → List (Key × Input Val)
  | .external (.invoke key input) => [(key, input)]
  | _ => []

def actualCalls (word : List (Label n Val)) : List (Key × Input Val) :=
  word.flatMap (fun label => label.2.call)

def Phase.callInput : Phase n Val → Option (Input Val)
  | .collect input _ _ | .propagate input _ _ => some input
  | .idle | .reply _ => none

structure SourceAudit (s : State m readers Val) (log : List (Mint Val))
    (seen : List (Key × Input Val)) : Prop where
  minted : ∀ w ∈ log, (w.1, .write w.2.value) ∈ seen
  active : ∀ p input, (s.phase p).callInput = some input → (s.key p, input) ∈ seen

private theorem Move.call_input_source {s t : State m readers Val} {p a}
    (move : Move p s a t) {seen : List (Key × Input Val)}
    (prior : ∀ q input, (s.phase q).callInput = some input → (s.key q, input) ∈ seen) :
    ∀ q input, (t.phase q).callInput = some input → (t.key q, input) ∈ seen ++ a.call := by
  intro q operation busy
  by_cases other : q ≠ p
  · rw [move.other_key other]
    exact List.mem_append_left _ (prior q operation ((move.other_phase other) ▸ busy))
  · have same := not_ne_iff.mp other
    subst q
    cases move with
    | invoke idle role =>
      simp only [Function.update_self, Phase.callInput, Option.some.injEq] at busy
      subst operation
      exact List.mem_append_right _ List.mem_cons_self
    | reply ready =>
      simp [Phase.callInput] at busy
    | load ready =>
      rename_i input j best
      simp only [Function.update_self, State.afterLoad] at busy
      have matching : input = operation := by
        split at busy <;> simpa only [Phase.callInput, Option.some.injEq] using busy
      subst operation
      exact List.mem_append_left _ (prior p input (ready ▸ rfl))
    | store ready =>
      rename_i input i item
      simp only [Function.update_self, State.afterStore] at busy
      have matching : input = operation := by
        split at busy
        · simpa only [Phase.callInput, Option.some.injEq] using busy
        · simp [Phase.callInput] at busy
      subst operation
      exact List.mem_append_left _ (prior p input (ready ▸ rfl))

theorem Move.write_source {s t : State m readers Val} {p a}
    (move : Move p s a t) {log seen} (audit : SourceAudit s log seen) :
    SourceAudit t (addMint s p a log) (seen ++ a.call) := by
  refine ⟨?_, move.call_input_source audit.active⟩
  intro w member
  unfold addMint at member
  split at member
  · exact List.mem_append_left _ (audit.minted w member)
  · rename_i freshly created
    rcases List.mem_cons.mp member with rfl | prior
    · obtain ⟨v, j, best, ready, _, rfl, _⟩ := move.mint_details created
      exact List.mem_append_left _ (audit.active p (.write v) (ready ▸ rfl))
    · exact List.mem_append_left _ (audit.minted w prior)

theorem LoggedRun.write_source {s t : State m readers Val} {word before after}
    (run : LoggedRun s before word t after) (seen : List (Key × Input Val))
    (audit : SourceAudit s before seen) :
    SourceAudit t after (seen ++ actualCalls word) := by
  induction run generalizing seen with
  | nil => simpa [actualCalls] using audit
  | cons move tail ih =>
    simpa [actualCalls, List.append_assoc] using ih _ (move.write_source audit)

theorem LoggedRun.mint_from_invocation {initial : Val} {t : State m readers Val} {word log}
    (run : LoggedRun (State.start initial) [] word t log) :
    ∀ w ∈ log, (w.1, .write w.2.value) ∈ actualCalls word := by
  have start : SourceAudit (State.start (m := m) (readers := readers) initial) [] [] := by
    constructor
    · simp
    · simp [State.start, Phase.callInput]
  simpa using (run.write_source [] start).minted

end DistributedAlgorithms.SharedMemory.VitanyiAwerbuch
