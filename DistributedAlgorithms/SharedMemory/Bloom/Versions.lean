import DistributedAlgorithms.SharedMemory.Bloom.History

namespace DistributedAlgorithms.SharedMemory.Bloom

open AtomicHistory RegisterPrecedence

section

/-- The tag can repeat on a writer's successive publications. Its
generation is the completed-call counter, plus one if this publication
has occurred and its acknowledgement is still pending. -/
def Protocol.generation (s : Protocol Tag Val readers) (p : Writer) : Nat :=
  s.serial (.inl p) + match s.writer p with
    | .ready => 1
    | _ => 0

theorem Step.generation {rules : Rules Tag} {s t : Protocol Tag Val readers} {port action}
    (step : Step rules Val readers port s action t) (p : Writer) :
    t.generation p = s.generation p + (match action with
      | .writeCell target => if target = p then 1 else 0
      | _ => 0) := by
  cases step with
  | invokeWrite idle =>
    rename_i value actor
    by_cases same : p = actor
    · subst p
      simp [Protocol.generation, idle]
    · simp [Protocol.generation, same]
  | sampleWrite phase =>
    rename_i value actor
    by_cases same : p = actor
    · subst p
      simp [Protocol.generation, phase]
    · simp [Protocol.generation, same]
  | publish phase =>
    rename_i actor value peer
    by_cases same : p = actor
    · subst p
      simp [Protocol.generation, phase]
    · simp [Protocol.generation, same, Ne.symm same]
  | replyWrite ready =>
    rename_i actor
    by_cases same : p = actor
    · subst p
      simp [Protocol.generation, ready]
    · have different : (Sum.inl p : Port readers) ≠ .inl actor := by simpa using same
      simp [Protocol.generation, same, different]
  | invokeRead | sampleFirst | sampleSecond | reread => simp [Protocol.generation]
  | replyRead =>
    simp [Protocol.generation]

theorem Step.generation_nondecreasing {rules : Rules Tag} {s t : Protocol Tag Val readers}
    {port action} (step : Step rules Val readers port s action t) (p : Writer) :
    s.generation p ≤ t.generation p := by
  rw [step.generation p]
  omega

/-- Pairing the integer tag with the generation distinguishes repeated
tags from one writer. Other writers have different tag parity. -/
def Protocol.version (s : Protocol Nat Val readers) (p : Writer) : Nat × Nat :=
  ((s.cell p).tag, s.generation p)

theorem version_writer {s t : Protocol Nat Val readers}
    (validS : s.integerTags.Invariant) (validT : t.integerTags.Invariant)
    {p q : Writer} (same : s.version p = t.version q) : p = q := by
  have eqTag := congrArg Prod.fst same
  have parityS := validS.parity p
  have parityT := validT.parity q
  have pari : p.parity = q.parity := by
    change (s.cell p).tag = (t.cell q).tag at eqTag
    change (s.cell p).tag % 2 = p.parity at parityS
    change (t.cell q).tag % 2 = q.parity at parityT
    rw [eqTag] at parityS
    exact parityS.symm.trans parityT
  cases p <;> cases q <;> simp_all [Writer.parity]

end

section

variable {Tag Val : Type} {readers : Nat}

/-- Lexicographic order on `(stamp, generation)` versions. -/
def VersionLE (a b : Nat × Nat) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)

/-- Strict lexicographic order on `(stamp, generation)` versions. -/
def VersionLT (a b : Nat × Nat) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

instance (a b : Nat × Nat) : Decidable (VersionLE a b) :=
  inferInstanceAs (Decidable (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)))

instance (a b : Nat × Nat) : Decidable (VersionLT a b) :=
  inferInstanceAs (Decidable (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)))

theorem VersionLE.refl (a : Nat × Nat) : VersionLE a a :=
  Or.inr ⟨rfl, Nat.le_refl _⟩

theorem VersionLE.trans {a b c : Nat × Nat} (hab : VersionLE a b) (hbc : VersionLE b c) :
    VersionLE a c := by
  rcases hab with h1 | ⟨e1, g1⟩ <;> rcases hbc with h2 | ⟨e2, g2⟩
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inr ⟨by omega, by omega⟩

theorem VersionLE.antisymm {a b : Nat × Nat} (hab : VersionLE a b) (hba : VersionLE b a) :
    a = b := by
  rcases a with ⟨a1, a2⟩
  rcases b with ⟨b1, b2⟩
  rcases hab with h1 | ⟨e1, g1⟩ <;> rcases hba with h2 | ⟨e2, g2⟩
  · omega
  · omega
  · omega
  · exact Prod.ext e1 (by omega)

theorem VersionLE.total (a b : Nat × Nat) : VersionLE a b ∨ VersionLE b a := by
  by_cases h1 : a.1 < b.1
  · exact Or.inl (Or.inl h1)
  · by_cases h2 : b.1 < a.1
    · exact Or.inr (Or.inl h2)
    · have eq : a.1 = b.1 := by omega
      by_cases h3 : a.2 ≤ b.2
      · exact Or.inl (Or.inr ⟨eq, h3⟩)
      · exact Or.inr (Or.inr ⟨eq.symm, by omega⟩)

theorem VersionLT.irrefl (a : Nat × Nat) : ¬ VersionLT a a := by
  rintro (h | ⟨_, h⟩) <;> omega

theorem VersionLT.le {a b : Nat × Nat} (h : VersionLT a b) : VersionLE a b := by
  rcases h with h | ⟨e, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨e, by omega⟩

theorem VersionLT.ne {a b : Nat × Nat} (h : VersionLT a b) : a ≠ b := by
  intro eq
  subst eq
  exact VersionLT.irrefl _ h

theorem VersionLT.trans {a b c : Nat × Nat} (hab : VersionLT a b) (hbc : VersionLT b c) :
    VersionLT a c := by
  rcases hab with h1 | ⟨e1, g1⟩ <;> rcases hbc with h2 | ⟨e2, g2⟩
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inr ⟨by omega, by omega⟩

theorem VersionLE.trans_lt {a b c : Nat × Nat} (hab : VersionLE a b) (hbc : VersionLT b c) :
    VersionLT a c := by
  rcases hab with h1 | ⟨e1, g1⟩ <;> rcases hbc with h2 | ⟨e2, g2⟩
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inr ⟨by omega, by omega⟩

theorem VersionLT.trans_le {a b c : Nat × Nat} (hab : VersionLT a b) (hbc : VersionLE b c) :
    VersionLT a c := by
  rcases hab with h1 | ⟨e1, g1⟩ <;> rcases hbc with h2 | ⟨e2, g2⟩
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inr ⟨by omega, by omega⟩

/-- Maximum of two `(stamp, generation)` versions in lexicographic order. -/
def versionMax (a b : Nat × Nat) : Nat × Nat :=
  if VersionLE a b then b else a

theorem versionLE_max_left (a b : Nat × Nat) : VersionLE a (versionMax a b) := by
  unfold versionMax
  by_cases h : VersionLE a b
  · simp [h]
  · simp [h, VersionLE.refl]

theorem versionLE_max_right (a b : Nat × Nat) : VersionLE b (versionMax a b) := by
  unfold versionMax
  by_cases h : VersionLE a b
  · simp [h, VersionLE.refl]
  · simp only [ite_eq_right h]
    rcases VersionLE.total a b with hab | hba
    · exact absurd hab h
    · exact hba

theorem versionMax_le_iff {a b c : Nat × Nat} :
    VersionLE (versionMax a b) c ↔ VersionLE a c ∧ VersionLE b c := by
  constructor
  · intro h
    exact ⟨(versionLE_max_left a b).trans h, (versionLE_max_right a b).trans h⟩
  · rintro ⟨ha, hb⟩
    unfold versionMax
    by_cases h : VersionLE a b
    · simpa [ite_eq_left h] using hb
    · simpa [ite_eq_right h] using ha

theorem versionMax_lt_iff {a b c : Nat × Nat} :
    VersionLT (versionMax a b) c ↔ VersionLT a c ∧ VersionLT b c := by
  constructor
  · intro h
    exact ⟨(versionLE_max_left a b).trans_lt h, (versionLE_max_right a b).trans_lt h⟩
  · rintro ⟨ha, hb⟩
    unfold versionMax
    by_cases h : VersionLE a b
    · simpa [ite_eq_left h] using hb
    · simpa [ite_eq_right h] using ha

/-- The maximum version across the two writer cells in an integer state. -/
def Protocol.maxVersion (s : Protocol Nat Val readers) : Nat × Nat :=
  versionMax (s.version .first) (s.version .second)

theorem Protocol.version_le_maxVersion (s : Protocol Nat Val readers) (p : Writer) :
    VersionLE (s.version p) s.maxVersion := by
  cases p
  · exact versionLE_max_left _ _
  · exact versionLE_max_right _ _

theorem Protocol.maxVersion_le_iff {s : Protocol Nat Val readers} {v : Nat × Nat} :
    VersionLE s.maxVersion v ↔ ∀ p : Writer, VersionLE (s.version p) v := by
  constructor
  · intro h p
    exact (s.version_le_maxVersion p).trans h
  · intro h
    exact versionMax_le_iff.mpr ⟨h .first, h .second⟩

theorem Protocol.maxVersion_lt_iff {s : Protocol Nat Val readers} {v : Nat × Nat} :
    VersionLT s.maxVersion v ↔ ∀ p : Writer, VersionLT (s.version p) v := by
  constructor
  · intro h p
    exact (s.version_le_maxVersion p).trans_lt h
  · intro h
    exact versionMax_lt_iff.mpr ⟨h .first, h .second⟩

/-- Equal integer stamps in valid states belong to the same writer,
because the two writers maintain opposite tag parities. -/
theorem tag_writer {s t : Protocol Nat Val readers}
    (validS : s.integerTags.Invariant) (validT : t.integerTags.Invariant)
    {p q : Writer} (same : (s.cell p).tag = (t.cell q).tag) : p = q := by
  have parityS : (s.cell p).tag % 2 = p.parity := validS.parity p
  have parityT : (t.cell q).tag % 2 = q.parity := validT.parity q
  have pari : p.parity = q.parity := by
    rw [← parityS, same, parityT]
  cases p <;> cases q <;> simp_all [Writer.parity]

theorem Step.of_invokeRead {rules : Rules Tag} {s t : Protocol Tag Val readers}
    {port : Port readers} {p : Fin readers} {k : Key} {a : Action Val}
    (step : Step rules Val readers port s a t)
    (hport : port = .inr p) (ha : a = .external (.invoke k .read)) :
    s.reader p = .idle ∧ t.reader p = .first ∧ k = key s (.inr p) := by
  cases step with
  | invokeRead idle =>
    cases hport
    injection ha with hev
    injection hev with hk _
    exact ⟨idle, by simp, hk.symm⟩
  | _ => simp at hport ha

theorem Step.of_invokeWrite {rules : Rules Tag} {s t : Protocol Tag Val readers}
    {port : Port readers} {p : Writer} {k : Key} {value : Val} {a : Action Val}
    (step : Step rules Val readers port s a t)
    (hport : port = .inl p) (ha : a = .external (.invoke k (.write value))) :
    s.writer p = .idle ∧ t.writer p = .sample value ∧ k = key s (.inl p) := by
  cases step with
  | invokeWrite idle =>
    cases hport
    injection ha with hev
    injection hev with hk hin
    injection hin with hval
    exact ⟨idle, by simp [hval], hk.symm⟩
  | _ => simp at hport ha

theorem Step.of_reread {rules : Rules Tag} {s t : Protocol Tag Val readers}
    {port : Port readers} {p : Fin readers} {source : Writer} {a : Action Val}
    (step : Step rules Val readers port s a t)
    (hport : port = .inr p) (ha : a = .readValue source) :
    ∃ left right, s.reader p = .reread left right ∧ rules.permits left right source ∧
      t = {s with reader := Function.update s.reader p (.ready (s.cell source).value)} := by
  cases step with
  | reread phase select =>
    cases hport
    cases ha
    exact ⟨_, _, phase, select, rfl⟩
  | _ => simp at hport ha

theorem Step.of_reread_action {rules : Rules Tag} {s t : Protocol Tag Val readers}
    {port : Port readers} {source : Writer} {a : Action Val}
    (step : Step rules Val readers port s a t) (ha : a = .readValue source) :
    ∃ p left right, port = .inr p ∧ s.reader p = .reread left right ∧
      rules.permits left right source ∧
      t = {s with reader := Function.update s.reader p (.ready (s.cell source).value)} := by
  cases step with
  | reread phase select =>
    cases ha
    exact ⟨_, _, _, rfl, phase, select, rfl⟩
  | _ => simp at ha

theorem Step.of_publish {rules : Rules Tag} {s t : Protocol Tag Val readers}
    {port : Port readers} {p : Writer} {a : Action Val}
    (step : Step rules Val readers port s a t) (ha : a = .writeCell p) :
    port = .inl p ∧ ∃ value peer, s.writer p = .publish value peer ∧
      t = {s with cell := Function.update s.cell p ⟨rules.next p peer, value⟩
                  writer := Function.update s.writer p .ready} := by
  cases step with
  | publish phase =>
    cases ha
    exact ⟨rfl, _, _, phase, rfl⟩
  | _ => simp at ha

theorem Step.reread_version {s t : Protocol Nat Val readers} {port : Port readers}
    {source : Writer} {a : Action Val}
    (step : Step integer Val readers port s a t) (ha : a = .readValue source) (q : Writer) :
    t.version q = s.version q := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := step.of_reread_action ha
  rfl

theorem Step.tags_nondecreasing {s t : Protocol Nat Val readers} {port a}
    (step : Step integer Val readers port s a t) (valid : s.integerTags.Invariant) :
    ∀ p, s.integerTags.current p ≤ t.integerTags.current p := by
  rcases step.integer_tag_effect with same | move
  · intro p
    rw [same]
  · exact move.non_decreasing valid

theorem Step.version_nondecreasing {s t : Protocol Nat Val readers} {port a}
    (step : Step integer Val readers port s a t) (valid : s.integerTags.Invariant) (p : Writer) :
    VersionLE (s.version p) (t.version p) := by
  have htag : (s.cell p).tag ≤ (t.cell p).tag := step.tags_nondecreasing valid p
  have hgen : s.generation p ≤ t.generation p := step.generation_nondecreasing p
  by_cases hlt : (s.cell p).tag < (t.cell p).tag
  · exact Or.inl hlt
  · exact Or.inr ⟨Nat.le_antisymm htag (Nat.le_of_not_gt hlt), hgen⟩

theorem Run.integer_invariant {s t : Protocol Nat Val readers} {word}
    (run : Run integer s word t) (valid : s.integerTags.Invariant) :
    t.integerTags.Invariant := by
  induction run with
  | nil => exact valid
  | cons step _ ih => exact ih (step.integer_invariant valid)

theorem Run.tags_nondecreasing {s t : Protocol Nat Val readers} {word}
    (run : Run integer s word t) (valid : s.integerTags.Invariant) :
    ∀ p, s.integerTags.current p ≤ t.integerTags.current p := by
  induction run with
  | nil => intro p; exact Nat.le_refl _
  | cons step _ ih =>
    intro p
    exact (step.tags_nondecreasing valid p).trans (ih (step.integer_invariant valid) p)

theorem Run.generation_nondecreasing {rules : Rules Tag} {s t : Protocol Tag Val readers} {word}
    (run : Run rules s word t) (p : Writer) :
    s.generation p ≤ t.generation p := by
  induction run with
  | nil => exact Nat.le_refl _
  | cons step _ ih => exact (step.generation_nondecreasing p).trans ih

theorem Run.version_nondecreasing {s t : Protocol Nat Val readers} {word}
    (run : Run integer s word t) (valid : s.integerTags.Invariant) (p : Writer) :
    VersionLE (s.version p) (t.version p) := by
  induction run with
  | nil => exact VersionLE.refl _
  | cons step _ ih =>
    exact (step.version_nondecreasing valid p).trans (ih (step.integer_invariant valid))

theorem Run.maxVersion_nondecreasing {s t : Protocol Nat Val readers} {word}
    (run : Run integer s word t) (valid : s.integerTags.Invariant) :
    VersionLE s.maxVersion t.maxVersion := by
  rw [Protocol.maxVersion_le_iff]
  intro p
  exact (run.version_nondecreasing valid p).trans (t.version_le_maxVersion p)

/-- Tracks that any tags currently buffered in reader `p`'s local phase
were sampled from valid states at or after `start`, in sample order. -/
def ReaderSampledSince (start : Tags) (s : Protocol Nat Val readers) (p : Fin readers) : Prop :=
  match s.reader p with
  | .second left =>
      ∃ t1 : Tags, t1.Invariant ∧
        (∀ q, start.current q ≤ t1.current q) ∧
        (∀ q, t1.current q ≤ s.integerTags.current q) ∧
        left = t1.current .first
  | .reread left right =>
      ∃ t1 t2 : Tags, t1.Invariant ∧ t2.Invariant ∧
        (∀ q, start.current q ≤ t1.current q) ∧
        (∀ q, t1.current q ≤ t2.current q) ∧
        (∀ q, t2.current q ≤ s.integerTags.current q) ∧
        left = t1.current .first ∧ right = t2.current .second
  | _ => True

theorem Step.readerSampledSince {start : Tags} {s t : Protocol Nat Val readers} {port a}
    (step : Step integer Val readers port s a t)
    (valid : s.integerTags.Invariant)
    (afterStart : ∀ q, start.current q ≤ s.integerTags.current q)
    {p : Fin readers} (prior : ReaderSampledSince start s p) :
    ReaderSampledSince start t p := by
  have mono := step.tags_nondecreasing valid
  have preserve : t.reader p = s.reader p → ReaderSampledSince start t p := by
    intro h
    revert prior
    unfold ReaderSampledSince
    rw [h]
    cases s.reader p with
    | idle => intro _; trivial
    | first => intro _; trivial
    | second left =>
      rintro ⟨t1, inv1, le1, le2, eq1⟩
      exact ⟨t1, inv1, le1, fun q => (le2 q).trans (mono q), eq1⟩
    | reread left right =>
      rintro ⟨t1, t2, inv1, inv2, le1, le2, le3, eq1, eq2⟩
      exact ⟨t1, t2, inv1, inv2, le1, le2, fun q => (le3 q).trans (mono q), eq1, eq2⟩
    | ready value => intro _; trivial
  cases step with
  | invokeWrite | sampleWrite | publish | replyWrite => exact preserve rfl
  | invokeRead idle =>
    rename_i actor
    by_cases own : p = actor
    · subst actor
      simp [ReaderSampledSince]
    · exact preserve (by simp [own])
  | sampleFirst phase =>
    rename_i actor
    by_cases own : p = actor
    · subst actor
      simp only [ReaderSampledSince, Function.update_self]
      exact ⟨s.integerTags, valid, afterStart, mono, rfl⟩
    · exact preserve (by simp [own])
  | sampleSecond phase =>
    rename_i actor left
    by_cases own : p = actor
    · subst actor
      simp only [ReaderSampledSince, phase] at prior
      obtain ⟨t1, inv1, le1, le2, eq1⟩ := prior
      simp only [ReaderSampledSince, Function.update_self]
      exact ⟨t1, s.integerTags, inv1, valid, le1, le2, mono, eq1, rfl⟩
    · exact preserve (by simp [own])
  | reread phase select =>
    rename_i actor left right source
    by_cases own : p = actor
    · subst actor
      simp [ReaderSampledSince]
    · exact preserve (by simp [own])
  | replyRead phase =>
    rename_i actor value
    by_cases own : p = actor
    · subst actor
      simp [ReaderSampledSince]
    · exact preserve (by simp [own])

theorem Run.readerSampledSince {start : Tags} {s t : Protocol Nat Val readers} {word}
    (run : Run integer s word t)
    (valid : s.integerTags.Invariant)
    (afterStart : ∀ q, start.current q ≤ s.integerTags.current q)
    {p : Fin readers} (prior : ReaderSampledSince start s p) :
    ReaderSampledSince start t p := by
  induction run with
  | nil => exact prior
  | cons step _ ih =>
    exact ih (step.integer_invariant valid)
      (fun q => (afterStart q).trans (step.tags_nondecreasing valid q))
      (step.readerSampledSince valid afterStart prior)

/-- Tracks that any peer tag buffered by writer `p` for publication was
sampled at or after `start`. -/
def WriterSampledSince (start : Tags) (s : Protocol Nat Val readers) (p : Writer) : Prop :=
  match s.writer p with
  | .publish _ peer => start.current p.other ≤ peer
  | _ => True

theorem Step.writerSampledSince {start : Tags} {s t : Protocol Nat Val readers} {port a}
    (step : Step integer Val readers port s a t)
    (afterStart : ∀ q, start.current q ≤ s.integerTags.current q)
    {p : Writer} (prior : WriterSampledSince start s p) :
    WriterSampledSince start t p := by
  cases step with
  | invokeWrite idle =>
    rename_i value actor
    by_cases own : p = actor
    · subst actor
      simp [WriterSampledSince]
    · simpa [WriterSampledSince, own] using prior
  | sampleWrite phase =>
    rename_i value actor
    by_cases own : p = actor
    · subst actor
      simp only [WriterSampledSince, Function.update_self]
      exact afterStart p.other
    · simpa [WriterSampledSince, own] using prior
  | publish phase =>
    rename_i actor value peer
    by_cases own : p = actor
    · subst actor
      simp [WriterSampledSince]
    · simpa [WriterSampledSince, own] using prior
  | replyWrite ready =>
    rename_i actor
    by_cases own : p = actor
    · subst actor
      simp [WriterSampledSince]
    · simpa [WriterSampledSince, own] using prior
  | invokeRead | sampleFirst | sampleSecond | reread | replyRead => exact prior

theorem Run.writerSampledSince {start : Tags} {s t : Protocol Nat Val readers} {word}
    (run : Run integer s word t)
    (valid : s.integerTags.Invariant)
    (afterStart : ∀ q, start.current q ≤ s.integerTags.current q)
    {p : Writer} (prior : WriterSampledSince start s p) :
    WriterSampledSince start t p := by
  induction run with
  | nil => exact prior
  | cons step _ ih =>
    exact ih (step.integer_invariant valid)
      (fun q => (afterStart q).trans (step.tags_nondecreasing valid q))
      (step.writerSampledSince afterStart prior)

/-- Direct READ version lemma: if a reader's buffered samples were taken at or
after a valid invocation state `start`, and the reader executes an actual
integer reread, the observed cell version is at least `start.maxVersion` in
lexicographic `(stamp, generation)` order. -/
theorem reread_from_samples
    {start s t : Protocol Nat Val readers} {port : Port readers} {p : Fin readers}
    {source : Writer} {a : Action Val}
    (startValid : start.integerTags.Invariant)
    (rereadValid : s.integerTags.Invariant)
    (genMono : ∀ q, start.generation q ≤ s.generation q)
    (sampled : ReaderSampledSince start.integerTags s p)
    (step : Step integer Val readers port s a t)
    (hport : port = .inr p) (ha : a = .readValue source) :
    VersionLE start.maxVersion (t.version source) := by
  obtain ⟨left, right, phase, select, _⟩ := step.of_reread hport ha
  rw [step.reread_version ha source]
  simp only [ReaderSampledSince, phase] at sampled
  obtain ⟨t1, t2, inv1, inv2, le1, le2, le3, eqLeft, eqRight⟩ := sampled
  have hperm : permits (t1.current .first) (t2.current .second) source := by
    rw [← eqLeft, ← eqRight]
    exact select
  have hstampMax :
      max (start.integerTags.current .first) (start.integerTags.current .second) ≤
        s.integerTags.current source :=
    reread_not_before_invocation startValid inv1 inv2 le1 le2 le3 source hperm
  rw [Protocol.maxVersion_le_iff]
  intro q
  have hstamp : (start.cell q).tag ≤ (s.cell source).tag := by
    cases q
    · exact (Nat.le_max_left _ _).trans hstampMax
    · exact (Nat.le_max_right _ _).trans hstampMax
  by_cases hlt : (start.cell q).tag < (s.cell source).tag
  · exact Or.inl hlt
  · have heq : (start.cell q).tag = (s.cell source).tag := by omega
    have hwriter : q = source := tag_writer startValid rereadValid heq
    subst hwriter
    exact Or.inr ⟨heq, genMono _⟩

/-- Direct WRITE strict version lemma: if writer `p`'s buffered peer tag was
sampled at or after a valid invocation state `start`, and writer `p` executes
an actual integer publication, the published version strictly exceeds
`start.maxVersion` (and hence every version present at `start`), deriving the
equal-stamp case from the one-step increase of writer `p`'s generation. -/
theorem publish_from_sample
    {start s t : Protocol Nat Val readers} {port : Port readers} {p : Writer} {a : Action Val}
    (startValid : start.integerTags.Invariant)
    (genMono : start.generation p ≤ s.generation p)
    (sampled : WriterSampledSince start.integerTags s p)
    (step : Step integer Val readers port s a t)
    (ha : a = .writeCell p) :
    VersionLT start.maxVersion (t.version p) := by
  obtain ⟨_, value, peer, phase, ht⟩ := step.of_publish ha
  simp only [WriterSampledSince, phase] at sampled
  have htagPub : (t.cell p).tag = peer + 1 := by
    rw [ht]
    simp [integer]
  have hgenStep : t.generation p = s.generation p + 1 := by
    cases ha
    simpa using step.generation p
  have hgenLt : start.generation p < t.generation p := by omega
  rw [Protocol.maxVersion_lt_iff]
  intro q
  by_cases own : q = p
  · subst q
    have hneigh : (start.cell p).tag ≤ (start.cell p.other).tag + 1 :=
      startValid.neighboring p
    have hle : (start.cell p).tag ≤ (t.cell p).tag := by
      change (start.cell p.other).tag ≤ peer at sampled
      omega
    by_cases hlt : (start.cell p).tag < (t.cell p).tag
    · exact Or.inl hlt
    · exact Or.inr ⟨Nat.le_antisymm hle (Nat.le_of_not_gt hlt), hgenLt⟩
  · have hother : q = p.other := by
      cases p <;> cases q <;> simp_all [Writer.other]
    subst q
    have hlt : (start.cell p.other).tag < (t.cell p).tag := by
      change (start.cell p.other).tag ≤ peer at sampled
      omega
    exact Or.inl hlt

/-- Decomposed-run READ version lower bound: from an actual `invokeRead` step
at a valid state `sInv`, through any finite integer run, to an actual `reread`
step by the same reader, the inferred candidate version is at least
`sInv.maxVersion`. -/
theorem Run.reread_version_ge_invocation
    {sInv sAfter sReread sPost : Protocol Nat Val readers}
    {p : Fin readers} {k : Key} {source : Writer} {word : List (Label readers Val)}
    {portInv portReread : Port readers} {aInv aReread : Action Val}
    (validInv : sInv.integerTags.Invariant)
    (invStep : Step integer Val readers portInv sInv aInv sAfter)
    (hportInv : portInv = .inr p) (haInv : aInv = .external (.invoke k .read))
    (between : Run integer sAfter word sReread)
    (rereadStep : Step integer Val readers portReread sReread aReread sPost)
    (hportReread : portReread = .inr p) (haReread : aReread = .readValue source) :
    VersionLE sInv.maxVersion (sPost.version source) := by
  have ⟨_, hfirst, _⟩ := invStep.of_invokeRead hportInv haInv
  have validAfter : sAfter.integerTags.Invariant := invStep.integer_invariant validInv
  have validReread : sReread.integerTags.Invariant := between.integer_invariant validAfter
  have afterTags : ∀ q, sInv.integerTags.current q ≤ sAfter.integerTags.current q :=
    invStep.tags_nondecreasing validInv
  have sampledAfter : ReaderSampledSince sInv.integerTags sAfter p := by
    simp [ReaderSampledSince, hfirst]
  have sampledReread : ReaderSampledSince sInv.integerTags sReread p :=
    between.readerSampledSince validAfter afterTags sampledAfter
  have genMono : ∀ q, sInv.generation q ≤ sReread.generation q := fun q =>
    (invStep.generation_nondecreasing q).trans (between.generation_nondecreasing q)
  exact reread_from_samples validInv validReread genMono sampledReread
    rereadStep hportReread haReread

/-- Decomposed-run WRITE strict version bound: from an actual `invokeWrite` step
at a valid state `sInv`, through any finite integer run, to an actual `publish`
step by the same writer, the published version strictly exceeds `sInv.maxVersion`. -/
theorem Run.publish_version_gt_invocation
    {sInv sAfter sPub sPost : Protocol Nat Val readers}
    {p : Writer} {k : Key} {value : Val} {word : List (Label readers Val)}
    {portInv portPub : Port readers} {aInv aPub : Action Val}
    (validInv : sInv.integerTags.Invariant)
    (invStep : Step integer Val readers portInv sInv aInv sAfter)
    (hportInv : portInv = .inl p) (haInv : aInv = .external (.invoke k (.write value)))
    (between : Run integer sAfter word sPub)
    (pubStep : Step integer Val readers portPub sPub aPub sPost)
    (haPub : aPub = .writeCell p) :
    VersionLT sInv.maxVersion (sPost.version p) := by
  have ⟨_, hsample, _⟩ := invStep.of_invokeWrite hportInv haInv
  have validAfter : sAfter.integerTags.Invariant := invStep.integer_invariant validInv
  have afterTags : ∀ q, sInv.integerTags.current q ≤ sAfter.integerTags.current q :=
    invStep.tags_nondecreasing validInv
  have sampledAfter : WriterSampledSince sInv.integerTags sAfter p := by
    simp [WriterSampledSince, hsample]
  have sampledPub : WriterSampledSince sInv.integerTags sPub p :=
    between.writerSampledSince validAfter afterTags sampledAfter
  have genMono : sInv.generation p ≤ sPub.generation p :=
    (invStep.generation_nondecreasing p).trans (between.generation_nondecreasing p)
  exact publish_from_sample validInv genMono sampledPub pubStep haPub

end

section

def Protocol.activeInput (s : Protocol Tag Val readers) : Port readers → Option (Input Val)
  | .inl p =>
    match s.writer p with
    | .sample value | .publish value _ => some (.write value)
    | _ => none
  | .inr p =>
    match s.reader p with
    | .first | .second _ | .reread .. => some .read
    | _ => none

def Protocol.preparedReply (s : Protocol Tag Val readers) : Port readers → Option (Output Val)
  | .inl p => match s.writer p with | .ready => some .ack | _ => none
  | .inr p => match s.reader p with | .ready value => some (.value value) | _ => none

theorem Step.other_payload {rules : Rules Tag} {s t : Protocol Tag Val readers} {p q a}
    (step : Step rules Val readers p s a t) (other : q ≠ p) :
    t.activeInput q = s.activeInput q ∧ t.preparedReply q = s.preparedReply q := by
  cases q <;> cases step <;> simp_all [Protocol.activeInput, Protocol.preparedReply, Function.update_of_ne]

private theorem Step.invoke_payload {rules : Rules Tag} {s t : Protocol Tag Val readers} {p k input}
    (step : Step rules Val readers p s (.external (.invoke k input)) t) :
    t.activeInput p = some input := by
  cases step <;> simp [Protocol.activeInput]

private theorem Step.reply_payload {rules : Rules Tag} {s t : Protocol Tag Val readers} {p k out}
    (step : Step rules Val readers p s (.external (.respond k out)) t) :
    s.preparedReply p = some out := by
  cases step <;> simp_all [Protocol.preparedReply]

private theorem Step.internal_keeps_payload {rules : Rules Tag} {s t : Protocol Tag Val readers} {p a}
    (step : Step rules Val readers p s a t) (hidden : a.event = none)
    (credits : 2 ≤ t.instructions p) : t.activeInput p = s.activeInput p := by
  cases step <;>
    simp_all [Action.event, Protocol.instructions, Protocol.activeInput, WriterPhase.instructions,
      ReaderPhase.instructions]

private theorem Step.last_internal {rules : Rules Tag} {s t : Protocol Tag Val readers} {p a}
    (step : Step rules Val readers p s a t) (hidden : a.event = none) (remaining : s.instructions p = 2) :
    (∃ w value, p = .inl w ∧ a = .writeCell w ∧ s.activeInput p = some (.write value) ∧
      t.preparedReply p = some .ack ∧ (t.cell w).value = value) ∨
    (∃ reader source, p = .inr reader ∧ a = .readValue source ∧ s.activeInput p = some .read ∧
      t.preparedReply p = some (.value (s.cell source).value) ∧ t.cell = s.cell) := by
  cases step <;>
    simp_all [Action.event, Protocol.instructions, Protocol.activeInput, Protocol.preparedReply,
      WriterPhase.instructions, ReaderPhase.instructions]

namespace CallSpan

variable {rules : Rules Tag} {s t : Protocol Tag Val readers} {word}
variable {trace : Positions rules (s := s) (t := t) word} {p call input out}
variable (span : CallSpan trace p call input out)

theorem credit_monotone {lo hi : Nat} (after : span.issued.val + 1 ≤ lo)
    (ordered : lo ≤ hi) (before : hi ≤ span.answered.val) :
    (trace.state hi).instructions p ≤ (trace.state lo).instructions p := by
  induction ordered with
  | refl => exact Nat.le_refl _
  | @step k earlier ih =>
    let i : Fin word.length := ⟨k, by have := span.answered.isLt; omega⟩
    have bounds : i < span.answered := Nat.lt_of_succ_le before
    have credit := span.credit_step i (after.trans earlier) bounds
    have old := ih (by omega)
    change (trace.state (k + 1)).instructions p ≤ (trace.state lo).instructions p
    change (trace.state (k + 1)).instructions p + _ = (trace.state k).instructions p at credit
    omega

theorem active_input_at (i : Fin word.length) (after : span.issued.val + 1 ≤ i.val)
    (before : i ≤ span.answered) (credit : 2 ≤ (trace.state i.val).instructions p) :
    (trace.state i.val).activeInput p = some input := by
  have preserved (j : Nat) (inside : span.issued.val + 1 ≤ j) (bound : j ≤ i.val) :
      (trace.state j).activeInput p = some input := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases first : j + 1 = span.issued.val + 1
      · rw [first]
        exact span.invoke_step.invoke_payload
      · have prior : span.issued.val + 1 ≤ j := by omega
        let atJ : Fin word.length := ⟨j, by have := i.isLt; omega⟩
        have within : atJ < span.answered := by
          have upper : i.val ≤ span.answered.val := before
          change j < span.answered.val
          omega
        have lower := span.credit_monotone (lo := j + 1) (hi := i.val) inside bound before
        have observed := trace.step j atJ.isLt
        change Step rules Val readers (word.get atJ).1 (trace.state j) (word.get atJ).2 (trace.state (j + 1)) at observed
        have stable :
            (trace.state (j + 1)).activeInput p = (trace.state j).activeInput p := by
          by_cases own : (word.get atJ).1 = p
          · rw [own] at observed
            exact observed.internal_keeps_payload (span.isInternal atJ prior within own) (credit.trans lower)
          · exact (observed.other_payload (Ne.symm own)).1
        exact stable.trans (ih prior (by omega))
  exact preserved i.val after (Nat.le_refl _)

theorem reply_prepared_at (i : Fin word.length) (after : span.issued.val + 1 ≤ i.val)
    (order : i < span.answered) (credit : (trace.state (i.val + 1)).instructions p = 1) :
    (trace.state (i.val + 1)).preparedReply p = some out := by
  have preserved (j : Nat) (later : i.val + 1 ≤ j) (before : j ≤ span.answered.val) :
      (trace.state j).preparedReply p = (trace.state (i.val + 1)).preparedReply p := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases first : j + 1 = i.val + 1
      · rw [first]
      · have previous : i.val + 1 ≤ j := by omega
        let atJ : Fin word.length := ⟨j, by have := span.answered.isLt; omega⟩
        have left := span.credit_monotone (lo := i.val + 1) (hi := j) (by omega) previous (by omega)
        have right := span.credit_monotone (lo := j + 1) (hi := span.answered.val) (by omega) before (Nat.le_refl _)
        rw [credit] at left
        rw [span.reply_credit] at right
        have step := span.credit_step atJ (by dsimp [atJ]; omega) (Nat.lt_of_succ_le before)
        have other : (word.get atJ).1 ≠ p := by
          intro own
          rw [ite_eq_left own] at step
          change (trace.state (j + 1)).instructions p + 1 = (trace.state j).instructions p at step
          omega
        have actual := trace.step j atJ.isLt
        change Step rules Val readers (word.get atJ).1 (trace.state j) _ (trace.state (j + 1)) at actual
        exact (actual.other_payload (Ne.symm other)).2.trans (ih previous (by omega))
  have eq := preserved span.answered.val (Nat.succ_le_of_lt order) (Nat.le_refl _)
  exact eq.symm.trans span.reply_step.reply_payload

/-- A matching response uses the result of the call's actual last
primitive access. It is either publication of the invoked value or the
third read of the returned register value. -/
theorem last_access :
    ∃ i : Fin word.length, span.issued.val + 1 ≤ i.val ∧ i < span.answered ∧
      (word.get i).1 = p ∧ (trace.state i.val).instructions p = 2 ∧
      ((∃ writer value, p = .inl writer ∧ input = .write value ∧ (word.get i).2 = .writeCell writer ∧
          out = .ack ∧ ((trace.state (i.val + 1)).cell writer).value = value) ∨
        (∃ reader source, p = .inr reader ∧ input = .read ∧ (word.get i).2 = .readValue source ∧
          out = .value ((trace.state (i.val + 1)).cell source).value)) := by
  have enough : 2 ≤ (trace.state (span.issued.val + 1)).instructions p := by
    rw [span.input_credit]
    cases input <;> simp [invocationInstructions]
  obtain ⟨i, after, before, own, credits⟩ := span.find_instruction 2 enough (by decide)
  have step := trace.step i.val i.isLt
  change Step rules Val readers (word.get i).1 (trace.state i.val) (word.get i).2
    (trace.state (i.val + 1)) at step
  rw [own] at step
  have hidden := span.isInternal i after before own
  have cost := span.credit_step i after before
  rw [ite_eq_left own, credits] at cost
  have afterCredit : (trace.state (i.val + 1)).instructions p = 1 := by omega
  have inputAt := span.active_input_at i after before.le credits.ge
  have replyAt := span.reply_prepared_at i after before afterCredit
  refine ⟨i, after, before, own, credits, ?_⟩
  rcases step.last_internal hidden credits with ⟨writer, value, actor, action, argument, reply, published⟩ |
    ⟨reader, source, actor, action, argument, reply, unmodified⟩
  · exact Or.inl ⟨writer, value, actor, Option.some.inj (inputAt.symm.trans argument), action,
      Option.some.inj (replyAt.symm.trans reply), published⟩
  · rw [← unmodified] at reply
    exact Or.inr ⟨reader, source, actor, Option.some.inj (inputAt.symm.trans argument), action,
      Option.some.inj (replyAt.symm.trans reply)⟩

theorem effect_unique {i j : Fin word.length}
    (iAfter : span.issued.val + 1 ≤ i.val) (iBefore : i < span.answered)
    (jAfter : span.issued.val + 1 ≤ j.val) (jBefore : j < span.answered)
    (iOwn : (word.get i).1 = p) (jOwn : (word.get j).1 = p)
    (iCredit : (trace.state i.val).instructions p = 2)
    (jCredit : (trace.state j.val).instructions p = 2) : i = j := by
  have noEarly {a b : Fin word.length} (afterA : span.issued.val + 1 ≤ a.val)
      (beforeB : b < span.answered) (own : (word.get a).1 = p)
      (creditA : (trace.state a.val).instructions p = 2)
      (creditB : (trace.state b.val).instructions p = 2) (early : a < b) : False := by
    have spend := span.credit_step a afterA (early.trans beforeB)
    rw [ite_eq_left own] at spend
    have bound := span.credit_monotone (lo := a.val + 1) (hi := b.val)
      (by omega) (Nat.succ_le_of_lt early) beforeB.le
    omega
  rcases lt_trichotomy i j with earlier | same | later
  · exact (noEarly iAfter jBefore iOwn iCredit jCredit earlier).elim
  · exact same
  · exact (noEarly jAfter iBefore jOwn jCredit iCredit later).elim

end CallSpan

theorem Step.publication_credit {rules : Rules Tag} {s t : Protocol Tag Val readers} {p a w}
    (step : Step rules Val readers p s a t) (publish : a = .writeCell w) :
    p = .inl w ∧ s.instructions p = 2 := by
  obtain ⟨owner, _, _, phase, _⟩ := step.of_publish publish
  exact ⟨owner, by simp [owner, Protocol.instructions, phase, WriterPhase.instructions]⟩

end

section

private theorem Step.cell_preserved {rules : Rules Tag} {s t : Protocol Tag Val readers} {p a}
    (step : Step rules Val readers p s a t) (w : Writer) (other : a ≠ .writeCell w) :
    t.cell w = s.cell w ∧ t.generation w = s.generation w := by
  have budget := step.generation w
  cases step with
  | publish phase =>
    rename_i actor value peer
    have different : w ≠ actor := by
      intro same
      subst w
      exact other rfl
    exact ⟨by simp [different], by simpa [Ne.symm different] using budget⟩
  | invokeWrite | sampleWrite | replyWrite | invokeRead | sampleFirst | sampleSecond | reread | replyRead =>
    exact ⟨rfl, budget⟩

/-- Positive generations carry an exact record from a physical
publication. With generation zero the value is still the initial value. -/
theorem Positions.cell_origin {initial : Val} {t : Protocol Nat Val readers} {word}
    (trace : Positions integer (s := Protocol.initial integer initial) (t := t) word)
    (w : Writer) (atState : Nat) (bounded : atState ≤ word.length) :
    ((trace.state atState).generation w = 0 ∧ ((trace.state atState).cell w).tag = w.parity ∧ ((trace.state atState).cell w).value = initial) ∨
    ∃ pos : Fin word.length, pos.val < atState ∧ (word.get pos).2 = .writeCell w ∧
      (trace.state (pos.val + 1)).cell w = (trace.state atState).cell w ∧
      (trace.state (pos.val + 1)).generation w = (trace.state atState).generation w := by
  induction atState with
  | zero =>
    rw [trace.first]
    exact Or.inl ⟨rfl, rfl, rfl⟩
  | succ i ih =>
    let pos : Fin word.length := ⟨i, Nat.lt_of_succ_le bounded⟩
    have step := trace.step i pos.isLt
    change Step integer Val readers (word.get pos).1 (trace.state i) (word.get pos).2 (trace.state (i + 1)) at step
    by_cases publish : (word.get pos).2 = .writeCell w
    · exact Or.inr ⟨pos, Nat.lt_succ_self _, publish, rfl, rfl⟩
    · obtain ⟨cell, generation⟩ := step.cell_preserved w publish
      rw [cell, generation]
      rcases ih (by omega) with initialCell | ⟨last, prior, action, cell, generation⟩
      · exact Or.inl initialCell
      · exact Or.inr ⟨last, Nat.lt_succ_of_lt prior, action, cell, generation⟩

theorem Positions.integer_invariant {initial : Val} {t : Protocol Nat Val readers} {word}
    (trace : Positions integer (s := Protocol.initial integer initial) (t := t) word)
    (i : Nat) (bounded : i ≤ word.length) : (trace.state i).integerTags.Invariant := by
  obtain ⟨segment, run⟩ := trace.segment 0 i (Nat.zero_le _) bounded
  rw [trace.first] at run
  exact run.integer_invariant initial_invariant

theorem Positions.version_mono {initial : Val} {t : Protocol Nat Val readers} {word}
    (trace : Positions integer (s := Protocol.initial integer initial) (t := t) word)
    {i j : Nat} (ordered : i ≤ j) (bounded : j ≤ word.length) (w : Writer) :
    VersionLE ((trace.state i).version w) ((trace.state j).version w) := by
  obtain ⟨_, run⟩ := trace.segment i j ordered bounded
  exact run.version_nondecreasing (trace.integer_invariant i (ordered.trans bounded)) w

theorem Positions.generation_mono {rules : Rules Tag} {s t : Protocol Tag Val readers} {word}
    (trace : Positions rules (s := s) (t := t) word)
    {i j : Nat} (ordered : i ≤ j) (bounded : j ≤ word.length) (w : Writer) :
    (trace.state i).generation w ≤ (trace.state j).generation w := by
  obtain ⟨_, run⟩ := trace.segment i j ordered bounded
  exact run.generation_nondecreasing w

theorem Positions.publication_unique {rules : Rules Tag} {s t : Protocol Tag Val readers} {word}
    (trace : Positions rules (s := s) (t := t) word) {i j : Fin word.length} {w : Writer}
    (pubI : (word.get i).2 = .writeCell w) (pubJ : (word.get j).2 = .writeCell w)
    (same : (trace.state (i.val + 1)).generation w = (trace.state (j.val + 1)).generation w) :
    i = j := by
  have strict {a b : Fin word.length} (before : a < b) (later : (word.get b).2 = .writeCell w) :
      (trace.state (a.val + 1)).generation w < (trace.state (b.val + 1)).generation w := by
    have le := trace.generation_mono (Nat.succ_le_of_lt before) b.isLt.le w
    have act := trace.step b.val b.isLt
    change Step rules Val readers (word.get b).1 _ (word.get b).2 _ at act
    rw [later] at act
    have increase : (trace.state (b.val + 1)).generation w = (trace.state b.val).generation w + 1 := by
      simpa using act.generation w
    exact le.trans_lt (by omega)
  rcases lt_trichotomy i j with earlier | equal | later
  · exact ((Nat.ne_of_lt (strict earlier pubJ)) same).elim
  · exact equal
  · exact ((Nat.ne_of_lt (strict later pubI)) same.symm).elim

end

section

abbrev PhysicalProjection (word : List (Label readers Val)) :=
  VitanyiAwerbuch.Projection (fun label => label.2.event) word

structure ChosenEffect {s t : Protocol Nat Val readers} {word : List (Label readers Val)}
    (trace : Positions integer (s := s) (t := t) word) (projection : PhysicalProjection word)
    (op : Chosen (observe word)) where
  owner : Port readers
  span : CallSpan trace owner op.key op.input op.output
  reply : Fin (observe word).length
  invocationIndex : span.issued = projection.index op.invocation
  replyIndex : span.answered = projection.index reply
  replyFound : op.response = some reply
  access : Fin word.length
  afterInvocation : span.issued.val + 1 ≤ access.val
  beforeReply : access < span.answered
  accessOwner : (word.get access).1 = owner
  accessCredit : (trace.state access.val).instructions owner = 2
  source : Writer
  kind :
    (∃ value, owner = .inl source ∧ op.input = .write value ∧ (word.get access).2 = .writeCell source ∧
      op.output = .ack ∧ ((trace.state (access.val + 1)).cell source).value = value) ∨
    (∃ reader, owner = .inr reader ∧ op.input = .read ∧ (word.get access).2 = .readValue source ∧
      op.output = .value ((trace.state (access.val + 1)).cell source).value)

theorem ChosenEffect.exists_of_valid {s t : Protocol Nat Val readers} {word : List (Label readers Val)}
    (trace : Positions integer (s := s) (t := t) word) (projection : PhysicalProjection word)
    (op : Chosen (observe word)) (valid : op.Valid) (reply : Fin (observe word).length)
    (found : op.response = some reply) : Nonempty (ChosenEffect trace projection op) := by
  have response := valid.2
  rw [found] at response
  let issued := projection.index op.invocation
  let answered := projection.index reply
  have issuedEvent := Positions.Visible.emitted (projection := projection) op.invocation
  have answeredEvent := Positions.Visible.emitted (projection := projection) reply
  rw [valid.1] at issuedEvent
  rw [response.2] at answeredEvent
  have actorInvoke := (trace.event_at issued issuedEvent).1
  have actorReply := (trace.event_at answered answeredEvent).1
  have actor : (word.get answered).1 = (word.get issued).1 :=
    portNumber_injective (actorReply.symm.trans actorInvoke)
  let span : CallSpan trace (word.get issued).1 op.key op.input op.output :=
    ⟨issued, answered, projection.mono response.1, rfl, actor, issuedEvent, answeredEvent⟩
  obtain ⟨i, after, before, owner, credit, written | read⟩ := span.last_access
  · obtain ⟨source, value, ownerWriter, payload, access, ack, stored⟩ := written
    exact ⟨⟨_, span, reply, rfl, rfl, found, i, after, before, owner, credit, source,
      Or.inl ⟨value, ownerWriter, payload, access, ack, stored⟩⟩⟩
  · obtain ⟨reader, source, ownerReader, payload, access, provided⟩ := read
    exact ⟨⟨_, span, reply, rfl, rfl, found, i, after, before, owner, credit, source,
      Or.inr ⟨reader, ownerReader, payload, access, provided⟩⟩⟩

namespace ChosenEffect

variable {initial : Val} {t : Protocol Nat Val readers} {word : List (Label readers Val)}
variable {trace : Positions integer (s := Protocol.initial integer initial) (t := t) word}
variable {projection : PhysicalProjection word} {op : Chosen (observe word)}
variable (witness : ChosenEffect trace projection op)

def post : Protocol Nat Val readers := trace.state (witness.access.val + 1)

theorem write_kind {v : Val} (written : writtenValue op.input = some v) :
    witness.owner = .inl witness.source ∧ (word.get witness.access).2 = .writeCell witness.source ∧
      op.output = .ack ∧ (witness.post.cell witness.source).value = v := by
  rcases witness.kind with ⟨value, owner, input, action, ack, stored⟩ |
    ⟨reader, owner, input, action, read⟩
  · rw [input] at written
    have same := Option.some.inj written
    exact ⟨owner, action, ack, stored.trans same⟩
  · rw [input] at written
    cases written

theorem read_kind (read : op.input = .read) :
    (∃ reader, witness.owner = .inr reader) ∧
    (word.get witness.access).2 = .readValue witness.source ∧
      op.output = .value (witness.post.cell witness.source).value := by
  rcases witness.kind with ⟨value, owner, input, action, ack, stored⟩ |
    ⟨reader, owner, input, action, out⟩
  · rw [read] at input
    cases input
  · exact ⟨⟨reader, owner⟩, action, out⟩

theorem raw_after_invocation :
    VersionLE (trace.state witness.span.issued.val).maxVersion (witness.post.version witness.source) := by
  have correct := trace.integer_invariant witness.span.issued.val witness.span.issued.isLt.le
  obtain ⟨_, run⟩ := trace.segment (witness.span.issued.val + 1) witness.access.val
    witness.afterInvocation witness.access.isLt.le
  have step := trace.step witness.access.val witness.access.isLt
  change Step integer Val readers (word.get witness.access).1 _ (word.get witness.access).2 _ at step
  rcases witness.kind with ⟨value, owner, input, action, _, _⟩ | ⟨reader, owner, input, action, _⟩
  · exact (Run.publish_version_gt_invocation correct witness.span.invoke_step owner
      (by rw [input]) run step action).le
  · exact Run.reread_version_ge_invocation correct witness.span.invoke_step owner (by rw [input])
      run step (witness.accessOwner.trans owner) action

theorem raw_strict_after_invocation {v : Val} (written : writtenValue op.input = some v) :
    VersionLT (trace.state witness.span.issued.val).maxVersion (witness.post.version witness.source) := by
  obtain ⟨owner, action, _, _⟩ := witness.write_kind written
  have correct := trace.integer_invariant witness.span.issued.val witness.span.issued.isLt.le
  obtain ⟨_, run⟩ := trace.segment (witness.span.issued.val + 1) witness.access.val
    witness.afterInvocation witness.access.isLt.le
  have step := trace.step witness.access.val witness.access.isLt
  change Step integer Val readers (word.get witness.access).1 _ (word.get witness.access).2 _ at step
  have input : op.input = .write v := by cases h : op.input <;> simp_all [writtenValue]
  exact Run.publish_version_gt_invocation correct witness.span.invoke_step owner (by rw [input]) run step action

end ChosenEffect

end

end DistributedAlgorithms.SharedMemory.Bloom
