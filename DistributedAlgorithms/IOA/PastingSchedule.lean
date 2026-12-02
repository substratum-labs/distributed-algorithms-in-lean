import DistributedAlgorithms.IOA.FamilyProduct
import DistributedAlgorithms.IOA.SparseWord
import Mathlib.Basic.Countable.Basic

/-! Interleaving the action words for Lynch §8.2.1. A clock slot can attempt
the next shared occurrence or advance one private occurrence. Idle slots are
erased. The clock visits each kind of slot arbitrarily late. -/

namespace DistributedAlgorithms.IOA

/-- All occurrences belong to the indicated alphabet. -/
def Word.Over (w : Word Act) (alphabet : Act → Bool) : Prop :=
  ∀ n a, w.get? n = some a → alphabet a = true

/-- On a prescribed product-external word, membership in a component signature
agrees with membership in its external signature, before any execution is built. -/
theorem family_external_word_filter {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → Automaton (S i) Act} (h : FamilyCompatible A) {w : Word Act}
    (hw : w.Over (external (familyProduct A h))) (i : ι) :
    w.filter (signature (A i)) = w.filter (external (A i)) := by
  apply Word.filter_congr_on
  intro n a ha
  simpa [hw n a ha] using family_external_signature A h i a

namespace Pasting

variable {ι Act : Type} {S : ι → Type} {A : (i : ι) → Automaton (S i) Act}

/-- The two sides of the prescribed equality, with their respective alphabets. -/
private structure Alignment (A : (i : ι) → Automaton (S i) Act) where
  compat : FamilyCompatible A
  word : Word Act
  component : ι → Word Act
  visible : word.Over (external (familyProduct A compat))
  labeled : ∀ i, (component i).Over (signature (A i))
  agree : ∀ i, (component i).filter (external (A i)) = word.filter (external (A i))

private structure Cursor (ι : Type) where
  shared : Nat
  pos : ι → Nat

private def Ready (d : Alignment A) (c : Cursor ι) (a : Act) : Prop :=
  ∀ i, signature (A i) a = true → (d.component i).get? (c.pos i) = some a

/-- A shared turn waits for all participants. A component turn consumes at
most the next private action of its owner. -/
private noncomputable def attempt (d : Alignment A) (c : Cursor ι) :
    Option ι → Option Act := by
  classical
  exact fun
    | none => (d.word.get? c.shared).bind fun a => if Ready d c a then some a else none
    | some i => ((d.component i).get? (c.pos i)).bind (Option.guard (fun a => !external (A i) a))

private noncomputable def advance (d : Alignment A) (c : Cursor ι) (slot : Option Act) : Cursor ι :=
  ⟨c.shared + if slot.any (external (familyProduct A d.compat)) then 1 else 0,
   fun i => c.pos i + if slot.any (signature (A i)) then 1 else 0⟩

private noncomputable def cursor (d : Alignment A) (visit : Nat → Option ι) : Nat → Cursor ι
  | 0 => ⟨0, fun _ => 0⟩
  | t+1 => let c := cursor d visit t
           advance d c (attempt d c (visit t))

private noncomputable abbrev slot (d : Alignment A) (visit : Nat → Option ι) (t : Nat) :=
  attempt d (cursor d visit t) (visit t)

private theorem attempt_sound (d : Alignment A) (c : Cursor ι) {task a}
    (ha : attempt d c task = some a) :
    familyRole A a ≠ .absent ∧ Ready d c a ∧
      (external (familyProduct A d.compat) a = true → d.word.get? c.shared = some a) := by
  classical
  cases task with
  | none =>
    obtain ⟨b, hb, he⟩ := Option.bind_eq_some_iff.mp ha
    split at he <;> simp_all
    have vis := d.visible c.shared a hb
    exact fun hab => by simp [external, familyProduct, hab] at vis
  | some i =>
    obtain ⟨b, hb, he⟩ := Option.bind_eq_some_iff.mp ha
    simp only [Option.guard] at he
    split at he <;> simp_all
    rename_i hidden
    have sig := d.labeled i (c.pos i) a hb
    have priv : (A i).role a = .internal := by
      cases h : (A i).role a <;> simp_all [external, signature]
    have prod := familyRole_of_participant A d.compat i a
    rw [priv] at prod
    refine ⟨by simp [prod], ?_, by simp [external, familyProduct, prod]⟩
    intro j hj
    by_cases eq : i = j
    · subst j; exact hb
    · have hab := (d.compat.pairwise i j eq a).2.1 priv
      simp [signature, hab] at hj

private theorem shared_succ (d : Alignment A) (visit : Nat → Option ι) (t) :
    (cursor d visit (t+1)).shared = (cursor d visit t).shared +
      if (slot d visit t).any (external (familyProduct A d.compat)) then 1 else 0 := rfl

private theorem pos_succ (d : Alignment A) (visit : Nat → Option ι) (i t) :
    (cursor d visit (t+1)).pos i = (cursor d visit t).pos i +
      if (slot d visit t).any (signature (A i)) then 1 else 0 := rfl

private theorem shared_mono (d : Alignment A) (visit : Nat → Option ι) :
    Monotone (fun t => (cursor d visit t).shared) :=
  monotone_nat_of_le_succ fun _ => Nat.le_add_right ..

private theorem pos_mono (d : Alignment A) (visit : Nat → Option ι) (i) :
    Monotone (fun t => (cursor d visit t).pos i) :=
  monotone_nat_of_le_succ fun _ => Nat.le_add_right ..

/-- Number of external occurrences of this component before a word boundary. -/
private abbrev tally (w : Word Act) (B : Automaton T Act) :=
  w.count (Option.guard (external B))

private theorem tally_succ {w : Word Act} (B : Automaton T Act) {n a}
    (ha : w.get? n = some a) :
    tally w B (n+1) = tally w B n + if external B a then 1 else 0 := by
  cases h : external B a <;> simp [tally, Word.count_succ, ha, Option.guard, h]

/-- Each cursor has consumed the same number of shared occurrences as the
component sees in the consumed prefix of the prescribed word. -/
private theorem aligned (d : Alignment A) (visit : Nat → Option ι) (i t) :
    tally (d.component i) (A i) ((cursor d visit t).pos i) =
      tally d.word (A i) (cursor d visit t).shared := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [pos_succ, shared_succ]
    cases hs : slot d visit t with
    | none => simpa using ih
    | some a =>
      obtain ⟨_, ready, vis⟩ := attempt_sound d _ hs
      have law := family_external_signature A d.compat i a
      cases hp : external (familyProduct A d.compat) a <;> cases hi : signature (A i) a <;>
        simp [hp, hi] at law ⊢
      · exact ih
      · simp [tally_succ _ (ready i hi), ← law, ih]
      · simp [tally_succ _ (vis hp), ← law, ih]
      · simp [tally_succ _ (ready i hi), tally_succ _ (vis hp), ih]

private theorem filter_at {w : Word Act} {B : Automaton T Act} {n a}
    (he : w.get? n = some a) (ha : external B a = true) :
    (w.filter (external B)).get? (tally w B n) = some a :=
  Word.filterMap_at_count _ _ (by simp [he, Option.guard, ha])

private theorem filter_source {w : Word Act} {B : Automaton T Act} {k a}
    (he : (w.filter (external B)).get? k = some a) :
    ∃ n, tally w B n = k ∧ w.get? n = some a := by
  obtain ⟨n, hn, h⟩ := (Word.filterMap_get?_iff ..).1 he
  obtain ⟨b, hb, hba⟩ := Option.bind_eq_some_iff.mp h
  simp only [Option.guard] at hba
  split at hba <;> simp_all
  exact ⟨n, hn, hb⟩

private theorem tally_strict {w : Word Act} {B : Automaton T Act} {j k a}
    (he : w.get? j = some a) (ha : external B a = true) (hjk : j < k) :
    tally w B j < tally w B k := by
  have h : tally w B (j+1) ≤ tally w B k := Word.rank_mono _ hjk
  simp [tally_succ _ he, ha] at h
  omega

private theorem present_before {w : Word Act} {k n a} (hk : k ≤ n)
    (he : w.get? n = some a) : ∃ b, w.get? k = some b := by
  rcases Nat.eq_or_lt_of_le hk with rfl | h
  · exact ⟨_, he⟩
  · exact Option.isSome_iff_exists.mp (w.noHoles h (by simp [he]))

private theorem stabilizes {f : Nat → Nat} (mono : Monotone f) {T k}
    (bound : ∀ t ≥ T, f t ≤ k) :
    ∃ u ≥ T, ∀ t ≥ u, f t = f u := by
  induction k with
  | zero => exact ⟨T, le_rfl, fun t ht => by have := bound t ht; have := bound T le_rfl; omega⟩
  | succ k ih =>
    by_cases hit : ∃ u ≥ T, f u = k+1
    · obtain ⟨u, hu, eq⟩ := hit
      exact ⟨u, hu, fun t ht => le_antisymm (eq ▸ bound t (hu.trans ht)) (mono ht)⟩
    · apply ih
      intro t ht
      have := bound t ht
      have : f t ≠ k+1 := fun h => hit ⟨t, ht, h⟩
      omega

private theorem common_time {P : ι → Nat → Prop} (is : List ι)
    (each : ∀ i ∈ is, ∃ u, ∀ t ≥ u, P i t) :
    ∃ u, ∀ t ≥ u, ∀ i ∈ is, P i t := by
  induction is with
  | nil => simp
  | cons i is ih =>
    obtain ⟨u, hu⟩ := each i (by simp)
    obtain ⟨v, hv⟩ := ih (fun j hj => each j (by simp [hj]))
    refine ⟨max u v, fun t ht j hj => ?_⟩
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hu t ((le_max_left ..).trans ht)
    · exact hv t ((le_max_right ..).trans ht) _ hj

private def Recurrent (visit : Nat → Option ι) : Prop :=
  ∀ task T, ∃ t ≥ T, visit t = task

private theorem recurrent_visits (ι : Type) [Countable ι] :
    ∃ visit : Nat → Option ι, Recurrent visit := by
  obtain ⟨f, onto⟩ := exists_surjective_nat (Option ι)
  refine ⟨fun t => f t.unpair.1, fun task T => ?_⟩
  obtain ⟨j, rfl⟩ := onto task
  exact ⟨Nat.pair j T, Nat.right_le_pair .., by simp [Nat.unpair_pair]⟩

private theorem private_advance (d : Alignment A) {visit : Nat → Option ι} {i t a}
    (who : visit t = some i) (he : (d.component i).get? ((cursor d visit t).pos i) = some a)
    (priv : external (A i) a = false) :
    (cursor d visit t).pos i < (cursor d visit (t+1)).pos i := by
  have hs : slot d visit t = some a := by simp [slot, who, attempt, he, Option.guard, priv]
  simp [pos_succ, hs, d.labeled i _ a he]

/-- A stationary component is waiting at an external occurrence or has ended. -/
private theorem stationary_visible (d : Alignment A) {visit : Nat → Option ι}
    (often : Recurrent visit) {i u} (fixed : ∀ t ≥ u, (cursor d visit t).pos i =
      (cursor d visit u).pos i) {a}
    (he : (d.component i).get? ((cursor d visit u).pos i) = some a) :
    external (A i) a = true := by
  obtain ⟨t, ht, who⟩ := often (some i) u
  cases ha : external (A i) a with
  | true => rfl
  | false =>
    have lt := private_advance d who (by rwa [fixed t ht]) ha
    rw [fixed t ht, fixed (t+1) (by omega)] at lt
    exact (Nat.lt_irrefl _ lt).elim

/-- While the shared cursor waits at an occurrence, a participant can take
only the finite prefix up to its matching occurrence. It reaches that
occurrence because every preceding private step eventually gets a slot. -/
private theorem participant_ready (d : Alignment A) {visit : Nat → Option ι}
    (often : Recurrent visit) {T n a} (fixed : ∀ t ≥ T, (cursor d visit t).shared = n)
    (he : d.word.get? n = some a) (i : ι) (hi : signature (A i) a = true) :
    ∃ u, ∀ t ≥ u, (d.component i).get? ((cursor d visit t).pos i) = some a := by
  have vis : external (A i) a = true := by
    rw [← family_external_signature A d.compat, d.visible n a he, hi]; rfl
  have matchPos := filter_at he vis
  rw [← d.agree i] at matchPos
  obtain ⟨j, hj, hja⟩ := filter_source matchPos
  have aligned' t (ht : T ≤ t) : tally (d.component i) (A i) ((cursor d visit t).pos i) =
      tally (d.component i) (A i) j := by rw [aligned, fixed t ht, hj]
  have bound t (ht : T ≤ t) : (cursor d visit t).pos i ≤ j := by
    by_contra! h
    exact (Nat.ne_of_lt (tally_strict hja vis h)) (aligned' t ht).symm
  obtain ⟨u, hu, rest⟩ := stabilizes (pos_mono d visit i) bound
  have eq : (cursor d visit u).pos i = j := by
    rcases Nat.eq_or_lt_of_le (bound u hu) with eq | lt
    · exact eq
    · obtain ⟨b, hb⟩ := present_before lt.le hja
      exact ((Nat.ne_of_lt (tally_strict hb (stationary_visible d often rest hb) lt))
        (aligned' u hu)).elim
  exact ⟨u, fun t ht => by rw [rest t ht, eq, hja]⟩

/-- A bounded shared cursor would stop at a letter. Its finitely many
participants would all be ready together at a later shared turn. -/
private theorem shared_progress (d : Alignment A) {visit : Nat → Option ι}
    (often : Recurrent visit) {k a} (ha : d.word.get? k = some a) :
    ∃ t, k < (cursor d visit t).shared := by
  by_contra! bound
  obtain ⟨T, _, fixed⟩ := stabilizes (shared_mono d visit) (T := 0) (fun t _ => bound t)
  obtain ⟨b, hb⟩ := present_before (bound T) ha
  obtain ⟨members, mem⟩ := d.compat.finite_participation b
  obtain ⟨u, ready⟩ := common_time members (P := fun i t =>
    (d.component i).get? ((cursor d visit t).pos i) = some b) (fun i hi =>
      participant_ready d often fixed hb i (by simpa [signature] using (mem i).1 hi))
  obtain ⟨t, ht, who⟩ := often none (max T u)
  have hT := (le_max_left T u).trans ht
  have allReady : Ready d (cursor d visit t) b := fun i hi =>
    ready t ((le_max_right T u).trans ht) i ((mem i).2 (by simpa [signature] using hi))
  have hs : slot d visit t = some b := by simp [slot, who, attempt, fixed t hT, hb, allReady]
  have step := shared_succ d visit t
  rw [fixed t hT, fixed (t+1) (by omega)] at step
  simp [hs, d.visible _ b hb] at step

/-- A bounded local cursor with work remaining would stop at an external
occurrence. Passing its matching shared occurrence contradicts the tally. -/
private theorem component_progress (d : Alignment A) {visit : Nat → Option ι}
    (often : Recurrent visit) (i) {k a} (ha : (d.component i).get? k = some a) :
    ∃ t, k < (cursor d visit t).pos i := by
  by_contra! bound
  obtain ⟨u, _, rest⟩ := stabilizes (pos_mono d visit i) (T := 0) (fun t _ => bound t)
  obtain ⟨b, hb⟩ := present_before (bound u) ha
  have vis := stationary_visible d often rest hb
  have matchPos := filter_at hb vis
  rw [d.agree i] at matchPos
  obtain ⟨n, hn, hnb⟩ := filter_source matchPos
  obtain ⟨t, ht⟩ := shared_progress d often hnb
  let v := max t u
  have passed : n < (cursor d visit v).shared :=
    ht.trans_le (shared_mono d visit (le_max_left t u))
  have lt := tally_strict hnb vis passed
  rw [hn, ← aligned, rest v (le_max_right t u)] at lt
  exact (Nat.lt_irrefl _ lt)

private theorem selected_isSome (e : Option Act) (p : Act → Bool) :
    (e.bind (Option.guard p)).isSome = e.any p := by
  cases e with
  | none => rfl
  | some a => cases h : p a <;> simp [Option.guard, h]

/-- Identify a packed subword using the cursor that advances on precisely its
selected slots. -/
private theorem packed_filter_eq (slots : Nat → Option Act) (p : Act → Bool) (w : Word Act)
    (c : Nat → Nat) (start : c 0 = 0)
    (step : ∀ t, c (t+1) = c t + if (slots t).any p then 1 else 0)
    (sound : ∀ t a, slots t = some a → p a = true → w.get? (c t) = some a)
    (progress : ∀ k a, w.get? k = some a → ∃ t, k < c t) :
    (Word.pack slots).filter p = w := by
  unfold Word.filter
  rw [Word.pack_filterMap]
  have counts (t) : Word.rank (fun s => ((slots s).bind (Option.guard p)).isSome) t = c t := by
    induction t with
    | zero => exact start.symm
    | succ t ih => rw [step, Word.rank, selected_isSome, ih]
  apply Word.pack_eq
  · intro t a hs
    rw [counts]
    obtain ⟨b, hb, hba⟩ := Option.bind_eq_some_iff.mp hs
    simp only [Option.guard] at hba
    split at hba <;> simp_all
  · simpa only [counts] using progress

end Pasting

open Pasting in
/-- Interleave the component action words, preserving each signature subword
and realizing the prescribed product-external word. -/
theorem family_action_interleaving [Countable ι] {S : ι → Type}
    {A : (i : ι) → Automaton (S i) Act} (h : FamilyCompatible A)
    {w : Word Act} (hw : w.Over (external (familyProduct A h)))
    (v : ι → Word Act) (hv : ∀ i, (v i).Over (signature (A i)))
    (agree : ∀ i, (v i).filter (external (A i)) = w.filter (signature (A i))) :
    ∃ u : Word Act, u.Over (signature (familyProduct A h)) ∧
      u.filter (external (familyProduct A h)) = w ∧ ∀ i, u.filter (signature (A i)) = v i := by
  let d : Alignment A := ⟨h, w, v, hw, hv, fun i =>
    (agree i).trans (family_external_word_filter h hw i)⟩
  obtain ⟨visit, often⟩ := recurrent_visits ι
  refine ⟨Word.pack (slot d visit), ?_, ?_, ?_⟩
  · intro k a ha
    obtain ⟨t, _, he⟩ := (Word.pack_get?_iff ..).1 ha
    simpa [signature, familyProduct] using (attempt_sound d _ he).1
  · exact packed_filter_eq _ _ _ (fun t => (cursor d visit t).shared) rfl
      (shared_succ d visit) (fun _ _ he => (attempt_sound d _ he).2.2)
      (fun _ _ he => shared_progress d often he)
  · intro i
    exact packed_filter_eq _ _ _ (fun t => (cursor d visit t).pos i) rfl
      (pos_succ d visit i) (fun _ _ he => (attempt_sound d _ he).2.1 i)
      (fun _ _ he => component_progress d often i he)

end DistributedAlgorithms.IOA
