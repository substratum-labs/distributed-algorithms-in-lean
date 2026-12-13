import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-!
# Ben-Or crash consensus: round histories

Reports carry an estimate. Proposals are either a justified value or an
abstention. Each recipient waits for a set of distinct senders, with round and
phase tags. Rounds can overlap and participants that crash may leave a partial
history. A decision is an output, and the process continues helping its peers.
-/

namespace DistributedAlgorithms.IOA.AsyncBenOr

open Finset

open scoped Classical

abbrev Actor (n : Nat) := Fin n

structure Wait (n : Nat) where
  time : Nat
  senders : Finset (Actor n)

structure Trace (n : Nat) where
  entry : Nat → Actor n → Option (Nat × Bool)
  report : Nat → Actor n → Option Nat
  propose : Nat → Actor n → Option (Wait n × Option Bool)
  finish : Nat → Actor n → Option (Wait n × Bool × Bool)
  reportReceipt : Nat → Actor n → Actor n → Option Nat
  proposalReceipt : Nat → Actor n → Actor n → Option Nat

variable {n f : Nat}

def Trace.Majority (T : Trace n) (r t : Nat) (v : Bool) : Prop :=
  ∃ S : Finset (Actor n), n < 2 * S.card ∧
    ∀ p ∈ S, ∃ u ≤ t, T.entry r p = some (u, v)

def Trace.Reports (T : Trace n) (r : Nat) (w : Wait n) (v : Bool) : Prop :=
  ∃ S ⊆ w.senders, n < 2 * (S : Finset (Actor n)).card ∧
    ∀ p ∈ S, ∃ u, T.entry r p = some (u, v)

def Trace.Proposed (T : Trace n) (r : Nat) (p : Actor n) (v : Bool) : Prop :=
  ∃ w, T.propose r p = some (w, some v)

def Trace.Decided (T : Trace n) (r : Nat) (p : Actor n) (v : Bool) : Prop :=
  ∃ w, T.finish r p = some (w, v, true)

def Trace.Locked (T : Trace n) (r : Nat) (v : Bool) : Prop :=
  ∀ p t b, T.entry r p = some (t, b) → b = v

structure Valid (T : Trace n) (f : Nat) (input : Actor n → Bool)
    (coin : Nat → Actor n → Bool) : Prop where
  initial : ∀ p, T.entry 0 p = some (0, input p)
  next : ∀ r p t v,
    T.entry (r + 1) p = some (t, v) ↔ ∃ w d, T.finish r p = some (w, v, d) ∧ t = w.time + 1
  report : ∀ {r p t}, T.report r p = some t → ∃ u v, T.entry r p = some (u, v) ∧ u ≤ t
  reportReceipt : ∀ {r p q t}, T.reportReceipt r p q = some t →
    ∃ u < t, T.report r p = some u
  proposalReceipt : ∀ {r p q t}, T.proposalReceipt r p q = some t →
    ∃ w v, T.propose r p = some (w, v) ∧ w.time < t
  propose : ∀ {r p w v}, T.propose r p = some (w, v) →
    (∃ t < w.time, T.report r p = some t) ∧
    w.senders.card = n - f ∧
    (∀ q ∈ w.senders, ∃ t ≤ w.time, T.reportReceipt r q p = some t) ∧
    (∀ b, v = some b ↔ T.Reports r w b)
  finish : ∀ {r p w b d}, T.finish r p = some (w, b, d) →
    (∃ w' v, T.propose r p = some (w', v) ∧ w'.time < w.time) ∧
    w.senders.card = n - f ∧
    (∀ q ∈ w.senders, ∃ t ≤ w.time, T.proposalReceipt r q p = some t) ∧
    ((∃ q ∈ w.senders, T.Proposed r q b) ∨
      ((∀ q ∈ w.senders, ∀ v, ¬ T.Proposed r q v) ∧ b = coin r p)) ∧
    (d = true ↔ ∃ S ⊆ w.senders, f < (S : Finset (Actor n)).card ∧
      ∀ q ∈ S, T.Proposed r q b)

variable {T : Trace n} {input : Actor n → Bool} {coin : Nat → Actor n → Bool}

theorem quorum_intersects {A B : Finset (Actor n)} (h : n < A.card + B.card) :
    ∃ p ∈ A, p ∈ B := by
  by_contra! no
  have hd : Disjoint A B := Finset.disjoint_left.mpr no
  have hc := Finset.card_le_univ (A ∪ B)
  rw [Finset.card_union_of_disjoint hd] at hc
  exact (by simpa using hc : A.card + B.card ≤ n).not_gt h

theorem majority_unique {r s t v b} (hv : T.Majority r s v) (hb : T.Majority r t b) :
    v = b := by
  obtain ⟨A, hA, hAv⟩ := hv
  obtain ⟨B, hB, hBb⟩ := hb
  obtain ⟨p, hp, hp'⟩ := quorum_intersects (A := A) (B := B) (by omega)
  obtain ⟨u, _, hu⟩ := hAv p hp
  obtain ⟨w, _, hw⟩ := hBb p hp'
  exact congrArg Prod.snd (Option.some.inj (hu.symm.trans hw))

theorem proposal_majority (V : Valid T f input coin) {r p v} (h : T.Proposed r p v) :
    ∃ t, T.Majority r t v := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨_, _, receipt, hv⟩ := V.propose hw
  obtain ⟨S, sub, large, origin⟩ := (hv v).mp rfl
  refine ⟨w.time, S, large, ?_⟩
  intro q hq
  obtain ⟨a, ha, hrecv⟩ := receipt q (sub hq)
  obtain ⟨b, hb, hsend⟩ := V.reportReceipt hrecv
  obtain ⟨c, u, hc, hcb⟩ := V.report hsend
  obtain ⟨c', hc'⟩ := origin q hq
  have heq := Option.some.inj (hc.symm.trans hc')
  cases heq
  exact ⟨c, by omega, hc⟩

theorem proposal_unique (V : Valid T f input coin) {r p q a b}
    (ha : T.Proposed r p a) (hb : T.Proposed r q b) : a = b := by
  obtain ⟨s, hs⟩ := proposal_majority V ha
  obtain ⟨t, ht⟩ := proposal_majority V hb
  exact majority_unique hs ht

/-- A completed round either adopts a real proposal in its receipt quorum,
or uses a local coin after finding that its quorum contains only abstentions. -/
theorem finish_value (V : Valid T f input coin) {r p w b d}
    (h : T.finish r p = some (w, b, d)) :
    (∃ q ∈ w.senders, T.Proposed r q b) ∨
      ((∀ q ∈ w.senders, ∀ v, ¬ T.Proposed r q v) ∧ b = coin r p) :=
  (V.finish h).2.2.2.1

theorem decision_locks (V : Valid T f input coin) {r p v} (h : T.Decided r p v) :
    T.Locked (r + 1) v := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨A, _, hA, hAv⟩ := (V.finish hw).2.2.2.2.mp rfl
  intro q t b hq
  obtain ⟨wait, d, finish, _⟩ := (V.next r q t b).mp hq
  have hc := (V.finish finish).2.1
  obtain ⟨s, hs, hs'⟩ := quorum_intersects (A := A) (B := wait.senders) (by omega)
  have hp := hAv s hs
  rcases finish_value V finish with ⟨j, _, hj⟩ | ⟨empty, _⟩
  · exact proposal_unique V hj hp
  · exact (empty s hs' v hp).elim

theorem locked_proposal (V : Valid T f input coin) (hf : 2 * f < n) {r v}
    (hlock : T.Locked r v) {p w b} (h : T.propose r p = some (w, b)) :
    b = some v := by
  obtain ⟨_, hcard, hrecv, rule⟩ := V.propose h
  apply (rule v).mpr
  refine ⟨w.senders, subset_rfl, by omega, ?_⟩
  intro q hq
  obtain ⟨t, _, ht⟩ := hrecv q hq
  obtain ⟨u, _, hu⟩ := V.reportReceipt ht
  obtain ⟨a, c, ha, _⟩ := V.report hu
  exact ⟨a, hlock q a c ha ▸ ha⟩

theorem locked_finish (V : Valid T f input coin) (hf : 2 * f < n) {r v}
    (hlock : T.Locked r v) {p w b d} (h : T.finish r p = some (w, b, d)) :
    b = v ∧ d = true := by
  obtain ⟨_, hcard, recv, _, rule⟩ := V.finish h
  have all : ∀ q ∈ w.senders, T.Proposed r q v := by
    intro q hq
    obtain ⟨t, _, ht⟩ := recv q hq
    obtain ⟨w', a, hw', _⟩ := V.proposalReceipt ht
    exact ⟨w', locked_proposal V hf hlock hw' ▸ hw'⟩
  have nonempty : w.senders.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨q, hq⟩ := nonempty
  have hb : b = v := by
    rcases finish_value V h with ⟨s, _, hs⟩ | ⟨empty, _⟩
    · exact proposal_unique V hs (all q hq)
    · exact (empty q hq v (all q hq)).elim
  subst b
  exact ⟨rfl, rule.mpr ⟨w.senders, subset_rfl, by omega, all⟩⟩

theorem locked_later (V : Valid T f input coin) (hf : 2 * f < n) {r s v}
    (hlock : T.Locked r v) (hrs : r ≤ s) : T.Locked s v := by
  induction s, hrs using Nat.le_induction with
  | base => exact hlock
  | succ s _ ih =>
    intro p t b h
    obtain ⟨w, d, hw, _⟩ := (V.next s p t b).mp h
    exact (locked_finish V hf ih hw).1

theorem uniform_agreement (V : Valid T f input coin) (hf : 2 * f < n)
    {r s p q a b} (ha : T.Decided r p a) (hb : T.Decided s q b) : a = b := by
  have ordered : ∀ {r s p q a b}, r ≤ s → T.Decided r p a → T.Decided s q b → a = b := by
    intro r s p q a b hrs ha hb
    rcases eq_or_lt_of_le hrs with rfl | hlt
    · obtain ⟨w, hw⟩ := ha
      obtain ⟨w', hw'⟩ := hb
      obtain ⟨A, _, hA, hAv⟩ := (V.finish hw).2.2.2.2.mp rfl
      obtain ⟨B, _, hB, hBb⟩ := (V.finish hw').2.2.2.2.mp rfl
      obtain ⟨p', hp'⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      obtain ⟨q', hq'⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
      exact proposal_unique V (hAv p' hp') (hBb q' hq')
    · obtain ⟨w, hw⟩ := hb
      exact (locked_finish V hf (locked_later V hf (decision_locks V ha) hlt) hw).1.symm
  rcases le_total r s with hrs | hsr
  · exact ordered hrs ha hb
  · exact (ordered hsr hb ha).symm

theorem uniform_validity (V : Valid T f input coin) (hf : 2 * f < n)
    {r p v} (h : T.Decided r p v) : ∃ q, input q = v := by
  by_contra! no
  have hlock : T.Locked 0 (!v) := by
    intro q t b he
    have hb := congrArg Prod.snd (Option.some.inj (he.symm.trans (V.initial q)))
    cases v <;> cases hi : input q <;> simp_all
  obtain ⟨w, hw⟩ := h
  have bad := (locked_finish V hf (locked_later V hf hlock (Nat.zero_le r)) hw).1
  cases v <;> simp at bad


/-- Fair executions have at most `f` stopped actors. Sending remains enabled
after entry, and each local wait remains enabled once enough distinct messages
arrive. A correct sender's broadcasts reach every correct recipient. An
actor that stops can leave a partial broadcast. Its recorded receipts
still have matching sends by `Valid`. -/
structure Fair (T : Trace n) (f : Nat) (correct : Finset (Actor n)) : Prop where
  enough : n - f ≤ correct.card
  report : ∀ r p, p ∈ correct → (T.entry r p).isSome → (T.report r p).isSome
  reportDelivery : ∀ r p q, p ∈ correct → q ∈ correct → (T.report r p).isSome →
    (T.reportReceipt r p q).isSome
  proposalDelivery : ∀ r p q, p ∈ correct → q ∈ correct → (T.propose r p).isSome →
    (T.proposalReceipt r p q).isSome
  propose : ∀ r p, p ∈ correct → (T.report r p).isSome →
    (∃ S : Finset (Actor n), n - f ≤ S.card ∧
      ∀ q ∈ S, (T.reportReceipt r q p).isSome) → (T.propose r p).isSome
  finish : ∀ r p, p ∈ correct → (T.propose r p).isSome →
    (∃ S : Finset (Actor n), n - f ≤ S.card ∧
      ∀ q ∈ S, (T.proposalReceipt r q p).isSome) → (T.finish r p).isSome
  stopped : ∀ p, p ∉ correct → ∃ r, ∀ s ≥ r, T.report s p = none

theorem correct_completes_every_round (V : Valid T f input coin) {C}
    (F : Fair T f C) (r : Nat) : ∀ p ∈ C, (T.finish r p).isSome := by
  have completes (r : Nat) (entry : ∀ p ∈ C, (T.entry r p).isSome) :
      ∀ p ∈ C, (T.finish r p).isSome := by
    have sent : ∀ p ∈ C, (T.report r p).isSome :=
      fun p hp => F.report r p hp (entry p hp)
    have proposed : ∀ p ∈ C, (T.propose r p).isSome := by
      intro p hp
      exact F.propose r p hp (sent p hp)
        ⟨C, F.enough, fun q hq => F.reportDelivery r q p hq hp (sent q hq)⟩
    intro p hp
    exact F.finish r p hp (proposed p hp)
      ⟨C, F.enough, fun q hq => F.proposalDelivery r q p hq hp (proposed q hq)⟩
  induction r with
  | zero =>
    exact completes 0 (fun p _ => by simp [V.initial p])
  | succ r ih =>
    apply completes
    intro p hp
    obtain ⟨⟨w, b, d⟩, hw⟩ := Option.isSome_iff_exists.mp (ih p hp)
    exact Option.isSome_iff_exists.mpr
      ⟨(w.time + 1, b), (V.next r p _ _).mpr ⟨w, d, hw, rfl⟩⟩

theorem locked_correct_decision (V : Valid T f input coin) (hf : 2 * f < n)
    {C} (F : Fair T f C) {r v} (hlock : T.Locked r v) :
    ∀ p ∈ C, T.Decided r p v := by
  intro p hp
  obtain ⟨⟨w, b, d⟩, h⟩ :=
    Option.isSome_iff_exists.mp (correct_completes_every_round V F r p hp)
  obtain ⟨rfl, rfl⟩ := locked_finish V hf hlock h
  exact ⟨w, h⟩

def Trace.HasFinishAt (T : Trace n) (r t : Nat) : Prop :=
  ∃ p w b d, T.finish r p = some (w, b, d) ∧ w.time = t

def Trace.FirstFinish (T : Trace n) (r t : Nat) : Prop :=
  T.HasFinishAt r t ∧ ∀ s, T.HasFinishAt r s → t ≤ s

theorem first_finish_exists (V : Valid T f input coin) (hf : 2 * f < n) {C}
    (F : Fair T f C) (r : Nat) : ∃ t, T.FirstFinish r t := by
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (by have := F.enough; omega : 0 < C.card)
  obtain ⟨⟨w, b, d⟩, hw⟩ :=
    Option.isSome_iff_exists.mp (correct_completes_every_round V F r p hp)
  let h : ∃ t, T.HasFinishAt r t := ⟨w.time, p, w, b, d, hw, rfl⟩
  exact ⟨Nat.find h, Nat.find_spec h, fun _ => Nat.find_min' h⟩

theorem finish_has_started_quorum (V : Valid T f input coin) (hf : 2 * f < n)
    {r t} (h : T.HasFinishAt r t) :
    ∃ S : Finset (Actor n), n < 2 * S.card ∧
      ∀ p ∈ S, ∃ u v, u < t ∧ T.entry r p = some (u, v) := by
  obtain ⟨p, w, b, d, hw, rfl⟩ := h
  obtain ⟨w', a, hw', earlier⟩ := (V.finish hw).1
  obtain ⟨_, card, recv, _⟩ := V.propose hw'
  refine ⟨w'.senders, by omega, ?_⟩
  intro q hq
  obtain ⟨x, hx, hr⟩ := recv q hq
  obtain ⟨y, hy, hs⟩ := V.reportReceipt hr
  obtain ⟨z, v, hz, ht⟩ := V.report hs
  exact ⟨z, v, by omega, hz⟩

/-- A completed round which actually needed its private random bit. -/
def Trace.Toss (T : Trace n) (r : Nat) (p : Actor n) (w : Wait n) : Prop :=
  ∃ b d, T.finish r p = some (w, b, d) ∧
    ∀ q ∈ w.senders, ∀ v, ¬ T.Proposed r q v

/-- Given the first completion times, choose the target before the outcome
of the requested coin is available. The third case may also change the
target of *late* tosses of the first round. -/
noncomputable def Trace.Target (T : Trace n) (r first second time : Nat) : Bool :=
  if T.Majority r first false then false
  else if T.Majority r first true then true
  else if time < second ∨ T.Majority (r + 1) second false then false
  else true

def Trace.Lucky (T : Trace n) (coin : Nat → Actor n → Bool)
    (r first second : Nat) : Prop :=
  ∀ s p w, (s = r ∨ s = r + 1) → T.Toss s p w →
    coin s p = T.Target r first second w.time

theorem lucky_epoch_locks (V : Valid T f input coin) (hf : 2 * f < n)
    {r first second} (hsecond : T.FirstFinish (r + 1) second)
    (lucky : T.Lucky coin r first second) :
    (∃ v, T.Locked (r + 1) v) ∨ (∃ v, T.Locked (r + 2) v) := by
  have lock {s v} (hepoch : s = r ∨ s = r + 1)
      (proposals : ∀ p b, T.Proposed s p b → b = v)
      (coins : ∀ p w, T.Toss s p w → T.Target r first second w.time = v) :
      T.Locked (s + 1) v := by
    intro p t b h
    obtain ⟨w, d, hw, _⟩ := (V.next s p t b).mp h
    rcases finish_value V hw with ⟨q, _, hq⟩ | ⟨empty, hcoin⟩
    · exact proposals q b hq
    · have toss : T.Toss s p w := ⟨b, d, hw, empty⟩
      exact hcoin.trans ((lucky s p w hepoch toss).trans (coins p w toss))
  have fromMajority {s t v} (h : T.Majority s t v) :
      ∀ p b, T.Proposed s p b → b = v := by
    intro p b hb
    obtain ⟨u, hu⟩ := proposal_majority V hb
    exact majority_unique hu h
  by_cases hfalse : T.Majority r first false
  · exact Or.inl ⟨false, lock (Or.inl rfl) (fromMajority hfalse)
      (fun _ _ _ => by simp [Trace.Target, hfalse])⟩
  by_cases htrue : T.Majority r first true
  · exact Or.inl ⟨true, lock (Or.inl rfl) (fromMajority htrue)
      (fun _ _ _ => by simp [Trace.Target, hfalse, htrue])⟩
  by_cases hnext : T.Majority (r + 1) second false
  · exact Or.inr ⟨false, lock (Or.inr rfl) (fromMajority hnext)
      (fun _ _ _ => by simp [Trace.Target, hfalse, htrue, hnext])⟩
  obtain ⟨S, hcard, hS⟩ := finish_has_started_quorum V hf hsecond.1
  have one : ∃ p t, t < second ∧ T.entry (r + 1) p = some (t, true) := by
    by_contra! no
    apply hnext
    refine ⟨S, hcard, ?_⟩
    intro p hp
    obtain ⟨t, b, ht, he⟩ := hS p hp
    cases b
    · exact ⟨t, by omega, he⟩
    · exact (no p t ht he).elim
  obtain ⟨p, t, ht, he⟩ := one
  obtain ⟨w, d, hw, htime⟩ := (V.next r p t true).mp he
  have firstProposals : ∀ q b, T.Proposed r q b → b = true := by
    rcases finish_value V hw with ⟨q, _, hq⟩ | ⟨empty, hc⟩
    · exact fun _ _ hv => proposal_unique V hv hq
    · have luckyBit := lucky r p w (Or.inl rfl) ⟨true, d, hw, empty⟩
      have earlier : w.time < second := by omega
      simp [Trace.Target, hfalse, htrue, earlier, ← hc] at luckyBit
  have earlyZero {p t} (he : T.entry (r + 1) p = some (t, false)) : t ≤ second := by
    obtain ⟨w, d, hw, htime⟩ := (V.next r p t false).mp he
    rcases finish_value V hw with ⟨q, _, hq⟩ | ⟨empty, hc⟩
    · exact False.elim (Bool.false_ne_true (firstProposals q false hq))
    · by_contra! late
      have luckyBit := lucky r p w (Or.inl rfl) ⟨false, d, hw, empty⟩
      have notEarlier : ¬ w.time < second := by omega
      simp [Trace.Target, hfalse, htrue, hnext, notEarlier, ← hc] at luckyBit
  have secondProposals : ∀ q b, T.Proposed (r + 1) q b → b = true := by
    intro q b hq
    cases b with
    | true => rfl
    | false =>
      obtain ⟨u, A, large, hA⟩ := proposal_majority V hq
      exact (hnext ⟨A, large, fun p hp => by
        obtain ⟨t, _, ht⟩ := hA p hp
        exact ⟨t, earlyZero ht, ht⟩⟩).elim
  right
  refine ⟨true, lock (Or.inr rfl) secondProposals ?_⟩
  intro p w toss
  obtain ⟨b, d, hw, _⟩ := toss
  have notEarlier : ¬ w.time < second :=
    Nat.not_lt.mpr (hsecond.2 w.time ⟨p, w, b, d, hw, rfl⟩)
  simp [Trace.Target, hfalse, htrue, hnext, notEarlier]

theorem finish_after_entry (V : Valid T f input coin) {r p w b d}
    (h : T.finish r p = some (w, b, d)) :
    ∃ t v, T.entry r p = some (t, v) ∧ t < w.time := by
  obtain ⟨a, v, ha, htime⟩ := (V.finish h).1
  obtain ⟨s, hs, hr⟩ := (V.propose ha).1
  obtain ⟨t, u, ht, hst⟩ := V.report hr
  exact ⟨t, u, ht, by omega⟩

theorem round_lt_finishTime (V : Valid T f input coin) {r p w b d}
    (h : T.finish r p = some (w, b, d)) : r < w.time := by
  induction r generalizing p w b d with
  | zero =>
    obtain ⟨t, _, _, ht⟩ := finish_after_entry V h
    omega
  | succ r ih =>
    obtain ⟨t, v, ht, hl⟩ := finish_after_entry V h
    obtain ⟨w', d', hw', he⟩ := (V.next r p t v).mp ht
    have := ih hw'
    omega

theorem first_finish_order (V : Valid T f input coin) {r first second}
    (hfirst : T.FirstFinish r first) (hsecond : T.FirstFinish (r + 1) second) :
    first < second := by
  obtain ⟨p, w, b, d, hw, he⟩ := hsecond.1
  obtain ⟨t, v, ht, ht'⟩ := finish_after_entry V hw
  obtain ⟨w', d', hw', he'⟩ := (V.next r p t v).mp ht
  have := hfirst.2 w'.time ⟨p, w', v, d', hw', rfl⟩
  omega

/-- The observable part of a history at the point of a coin request.
It includes whether a quorum was accepted at the current event, but need
not expose the outcome of that event's coin. -/
def Trace.ObservesSame (T U : Trace n) (time : Nat) : Prop :=
  (∀ r p t v, t ≤ time → (T.entry r p = some (t, v) ↔ U.entry r p = some (t, v))) ∧
  ∀ r t, t ≤ time → (T.HasFinishAt r t ↔ U.HasFinishAt r t)

theorem majority_observed {U : Trace n} {time r t v}
    (h : T.ObservesSame U time) (ht : t ≤ time) :
    T.Majority r t v ↔ U.Majority r t v := by
  constructor <;> rintro ⟨S, hS, hval⟩ <;> refine ⟨S, hS, ?_⟩ <;> intro p hp <;>
    obtain ⟨u, hu, he⟩ := hval p hp
  · exact ⟨u, hu, (h.1 r p u v (hu.trans ht)).mp he⟩
  · exact ⟨u, hu, (h.1 r p u v (hu.trans ht)).mpr he⟩

theorem target_observed {U : Trace n} {time r first first' second second'}
    (h : T.ObservesSame U time)
    (hf : T.FirstFinish r first) (hf' : U.FirstFinish r first')
    (hs : T.FirstFinish (r + 1) second) (hs' : U.FirstFinish (r + 1) second')
    (hle : first ≤ time) :
    T.Target r first second time = U.Target r first' second' time := by
  have hmin {s t u} (hT : T.FirstFinish s t) (hU : U.FirstFinish s u)
      (ht : t ≤ time) : t = u := by
    have le := hU.2 t ((h.2 s t ht).mp hT.1)
    exact le_antisymm (hT.2 u ((h.2 s u (le.trans ht)).mpr hU.1)) le
  obtain rfl := hmin hf hf' hle
  have hfalse := propext (majority_observed h (r := r) (v := false) hle)
  have htrue := propext (majority_observed h (r := r) (v := true) hle)
  by_cases after : second ≤ time
  · obtain rfl := hmin hs hs' after
    have hnext := propext (majority_observed h (r := r + 1) (v := false) after)
    simp [Trace.Target, hfalse, htrue, hnext]
  · have after' : ¬ second' ≤ time := by
      intro contra
      exact after ((hs.2 second' ((h.2 (r + 1) second' contra).mpr hs'.1)).trans contra)
    have early := Nat.lt_of_not_ge after
    have early' := Nat.lt_of_not_ge after'
    simp [Trace.Target, hfalse, htrue, early, early']

/-- On unanimous input, every correct process decides in its first round. -/
theorem unanimous_decides_first_round (V : Valid T f input coin) (hf : 2 * f < n)
    {C v} (F : Fair T f C) (unanimous : ∀ p, input p = v) :
    ∀ p ∈ C, T.Decided 0 p v := by
  apply locked_correct_decision V hf F
  intro p t b he
  exact (congrArg Prod.snd (Option.some.inj (he.symm.trans (V.initial p)))).trans (unanimous p)

end DistributedAlgorithms.IOA.AsyncBenOr
