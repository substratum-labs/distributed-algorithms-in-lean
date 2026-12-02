import DistributedAlgorithms.SparseCorrespondence
import DistributedAlgorithms.SparseTraffic

/-!
# FloodSet and OptFloodSet under the same stopping failures

Lynch, *Distributed Algorithms* (1996), §6.2.2, pp. 105–107, Lemmas 6.5–6.9.
Exercise 6.8 on p. 154 asks for the proofs of Lemmas 6.5–6.7.

The common logical boundary `t` counts completed rounds. Transition `t → t+1`
executes textbook round `t+1`. A stop at `t` permits partial sends in this
transition and freezes the sender's own receiving state at boundary `t`.
Both executions use the same inputs, stop times and directed crash fragments.
Both machines get their round index from this common clock. The sparse
state's `arrival` records the zero-based transition that installed its first
witness and stays fixed thereafter.
-/

namespace DistributedAlgorithms.OptFloodSet
open StoppingConsensus (Schedule PartialSends live emitted)
open SparseStopping

variable {n : Nat} {V : Type} [DecidableEq V]
variable (x : Fin n → V) (s : Schedule n) (g : PartialSends n) (f : Nat)

/-- The semantic OW. Append all actual payloads on each updating transition,
including receipts after witness installation. Repetitions preserve membership.
The sparse machine computes its sends independently of this observer. -/
def learned : Nat → Fin n → List V
  | 0, v => [x v]
  | t+1, v =>
    let old := learned t v
    if live s (t+1) v then
      old ++ (List.finRange n).filterMap (fun u => packet s g t (payload x s g f t) u v)
    else old

/-- Exactly one value by membership, allowing repeated list entries. -/
def Singleton (xs : List V) : Prop := ∃ a, ∀ b, b ∈ xs ↔ b = a

/-- Two distinct members, independently of order and multiplicity. -/
def Diverse (xs : List V) : Prop := ∃ a ∈ xs, ∃ b ∈ xs, a ≠ b

private theorem mem_step (t : Nat) (v : Fin n) (a : V) :
    a ∈ learned x s g f (t+1) v ↔ a ∈ learned x s g f t v ∨
      live s (t+1) v = true ∧ ∃ u, packet s g t (payload x s g f t) u v = some a := by
  cases h : live s (t+1) v <;> simp [learned, h, List.mem_filterMap]

/-- Input or an actual receipt in a strictly earlier round in which v updated. -/
theorem mem_learned_iff (t : Nat) (v : Fin n) (a : V) :
    a ∈ learned x s g f t v ↔ a = x v ∨
      ∃ r < t, live s (r+1) v = true ∧ ∃ u, packet s g r (payload x s g f r) u v = some a := by
  induction t with
  | zero => simp [learned]
  | succ t ih =>
    rw [mem_step, ih]
    constructor
    · rintro ((own | ⟨r, lt, got⟩) | got)
      · exact .inl own
      · exact .inr ⟨r, Nat.lt_succ_of_lt lt, got⟩
      · exact .inr ⟨t, Nat.lt_succ_self _, got⟩
    · rintro (own | ⟨r, lt, got⟩)
      · exact .inl (.inl own)
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with earlier | rfl
        · exact .inl (.inr ⟨r, earlier, got⟩)
        · exact .inr got

private theorem live_earlier {s : Schedule n} {r t : Nat} {v : Fin n}
    (le : r ≤ t) (alive : live s t v = true) : live s r v = true := by
  cases hs : s v <;> simp_all [live] <;> omega

/-- PR 18's `witness_origin`, with processing at the recorded arrival made
explicit even when the process has subsequently stopped. -/
theorem witness_processed (t : Nat) (v : Fin n) (a : V)
    (stored : (run x s g f t v).witness = some a) :
    ∃ r < t, live s (r+1) v = true ∧ ∃ u, (run x s g f t v).arrival = some r ∧
      packet s g r (payload x s g f r) u v = some a := by
  induction t with
  | zero => contradiction
  | succ t ih =>
    cases hv : live s (t+1) v with
    | true =>
      obtain ⟨r, lt, u, arrival, got⟩ := witness_origin x s g f (t+1) v a stored
      exact ⟨r, lt, live_earlier lt hv, u, arrival, got⟩
    | false =>
      have frozen : run x s g f (t+1) v = run x s g f t v := by simp [run, hv]
      rw [frozen] at stored ⊢
      obtain ⟨r, lt, got⟩ := ih stored
      exact ⟨r, Nat.lt_succ_of_lt lt, got⟩

private theorem processed_conflict {r t : Nat} {u v : Fin n} {a : V}
    (lt : r < t) (alive : live s (r+1) v = true)
    (got : packet s g r (payload x s g f r) u v = some a) (diff : a ≠ x v) :
    (run x s g f t v).witness.isSome = true := by
  induction lt with
  | refl =>
    simp only [run, alive, ite_true]
    exact install_receipt_conflict _ _ _ _ u a got diff
  | step _ ih =>
    obtain ⟨w, stored⟩ := Option.isSome_iff_exists.mp ih
    rw [run_retains x s g f _ v w stored, stored]
    rfl

/-- A processed difference installs evidence. Conversely, the stored first
witness differs from the input and occurs in a processed inbox. -/
theorem diverse_iff_witness (t : Nat) (v : Fin n) :
    Diverse (learned x s g f t v) ↔ (run x s g f t v).witness.isSome = true := by
  constructor
  · rintro ⟨a, ma, b, mb, ne⟩
    have conflict (c : V) (mem : c ∈ learned x s g f t v) (diff : c ≠ x v) :
        (run x s g f t v).witness.isSome = true := by
      obtain ⟨r, lt, alive, u, got⟩ := ((mem_learned_iff x s g f t v c).mp mem).resolve_left diff
      exact processed_conflict x s g f lt alive got diff
    by_cases own : a = x v
    · exact conflict b mb (fun hb => ne (own.trans hb.symm))
    · exact conflict a ma own
  · intro h
    obtain ⟨w, stored⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨r, lt, alive, u, _, got⟩ := witness_processed x s g f t v w stored
    exact ⟨w, (mem_learned_iff ..).mpr (.inr ⟨r, lt, alive, u, got⟩),
      x v, (mem_learned_iff ..).mpr (.inl rfl), (witness_in_full x s g f stored).1⟩

/-- Lynch, Lemma 6.5. One delivered full send transfers the entire old W. -/
theorem lemma_6_5_full_delivery (t : Nat) (u v : Fin n) (_round : t < f+1)
    (sent : emitted s g t u v = true) (updates : live s (t+1) v = true) :
    StoppingConsensus.run x s g t u ⊆ StoppingConsensus.run x s g (t+1) v := by
  intro a mem
  exact (StoppingConsensus.received_iff x s g t v updates a).mpr (.inr ⟨u, sent, mem⟩)

private theorem packet_source {t u v a}
    (got : packet s g t (payload x s g f t) u v = some a) :
    emitted s g t u v = true ∧ ((t = 0 ∧ a = x u) ∨ (run x s g f t u).witness = some a) := by
  cases he : emitted s g t u v with
  | false => simp [packet, he] at got
  | true =>
    refine ⟨rfl, ?_⟩
    rw [packet_eq_payload_of_emitted _ _ _ _ _ _ he] at got
    unfold payload localPayload at got
    split at got
    · split at got
      next first => exact .inl ⟨first, (Option.some.inj got).symm⟩
      next =>
        split at got
        · exact .inr got
        · contradiction
    · contradiction

omit [DecidableEq V] in
private theorem singleton_members_equal {xs : List V} {a b : V}
    (single : Singleton xs) (ma : a ∈ xs) (mb : b ∈ xs) : a = b := by
  obtain ⟨c, hc⟩ := single
  exact ((hc a).mp ma).trans ((hc b).mp mb).symm

/-- Lynch, Lemma 6.6. The link condition covers an actual nonempty packet or
an active sender with no scheduled payload. A crash can omit a due payload,
in which case an empty port alone supplies neither premise. On the diagonal
the same conclusions always follow from retention in `mem_step`. -/
theorem lemma_6_6_sparse_propagation (t : Nat) (u v : Fin n) (round : t < f+1)
    (updates : live s (t+1) v = true)
    (link : (∃ a, packet s g t (payload x s g f t) u v = some a) ∨
      (live s t u = true ∧ payload x s g f t u = none)) :
    (Singleton (learned x s g f t u) → learned x s g f t u ⊆ learned x s g f (t+1) v) ∧
    (Diverse (learned x s g f t u) → Diverse (learned x s g f (t+1) v)) := by
  -- In the first round the actual packet carries x u. In later rounds a
  -- sender active at t already broadcast x u to v on the first transition.
  have own : x u ∈ learned x s g f (t+1) v := by
    apply (mem_learned_iff ..).mpr
    by_cases same : u = v
    · exact .inl (congrArg x same)
    refine .inr ⟨0, Nat.zero_lt_succ _, live_earlier (by omega) updates, u, ?_⟩
    cases t with
    | zero =>
      rcases link with ⟨a, got⟩ | ⟨_, silent⟩
      · simp only [initial_payload, packet, (packet_source x s g f got).1, ite_true]
      · rw [initial_payload] at silent
        contradiction
    | succ t =>
      refine own_delivery x s g f u v ?_ same
      apply live_earlier (show 1 ≤ t+1 by omega)
      rcases link with ⟨a, got⟩ | ⟨alive, _⟩
      · cases hs : s u with
        | none => simp [live, hs]
        | some k =>
          by_cases past : k < t+1
          · rw [packet_after_crash s g _ _ _ _ _ hs past] at got
            contradiction
          · simp [live, hs, Nat.le_of_not_gt past]
      · exact alive
  constructor
  · intro single a mem
    have eq : a = x u := singleton_members_equal single mem ((mem_learned_iff ..).mpr (.inl rfl))
    exact eq.symm ▸ own
  · intro many
    obtain ⟨w, stored⟩ := Option.isSome_iff_exists.mp ((diverse_iff_witness ..).mp many)
    have positive : t ≠ 0 := by
      rintro rfl
      contradiction
    rcases link with ⟨a, got⟩ | ⟨active, silent⟩
    · rcases (packet_source x s g f got).2 with ⟨first, _⟩ | witness
      · exact False.elim (positive first)
      · exact ⟨a, (mem_step ..).mpr (.inr ⟨updates, u, got⟩),
          x u, own, (witness_in_full x s g f witness).1⟩
    · apply (diverse_iff_witness ..).mpr
      cases old : (run x s g f t v).witness with
      | some b =>
        rw [run_retains x s g f t v b old, old]
        rfl
      | none =>
        have pending := pending_among_survivors x s g f t v (Nat.pos_of_ne_zero positive)
          (Nat.le_of_lt round) (live_earlier (Nat.le_succ _) updates) old u active
        simp [payload, localPayload, round, positive, pending.2 w stored, stored] at silent

/-- Lynch, Lemma 6.7. Inclusion uses every processed payload, including
unselected receipts. At singleton W the two membership predicates coincide. -/
theorem lemma_6_7_learned_subset_full (t : Nat) (v : Fin n) (time : t ≤ f+1) :
    learned x s g f t v ⊆ StoppingConsensus.run x s g t v ∧
    (Singleton (StoppingConsensus.run x s g t v) →
      ∀ a, a ∈ learned x s g f t v ↔ a ∈ StoppingConsensus.run x s g t v) := by
  have sub : learned x s g f t v ⊆ StoppingConsensus.run x s g t v := by
    induction t with
    | zero => exact List.Subset.refl _
    | succ t ih =>
      intro a mem
      rcases (mem_step ..).mp mem with old | ⟨alive, u, got⟩
      · exact StoppingConsensus.retains x s g t v a (ih (by omega) old)
      · obtain ⟨sent, source⟩ := packet_source x s g f got
        apply lemma_6_5_full_delivery x s g f t u v (by omega) sent alive
        rcases source with ⟨_, rfl⟩ | stored
        · exact StoppingConsensus.retains_input x s g t u
        · exact (witness_in_full x s g f stored).2
  refine ⟨sub, fun single a => ⟨fun mem => sub mem, fun mem => ?_⟩⟩
  have eq := singleton_members_equal single mem (StoppingConsensus.retains_input x s g t v)
  exact (mem_learned_iff ..).mpr (.inl eq)

/-- Main-text Lemma 6.8 (distinct from Exercise 6.8 on p. 154). Full diversity
implies OW diversity through the deadline, also at a frozen process. -/
theorem diverse_of_full (t : Nat) (v : Fin n) (time : t ≤ f+1)
    (many : Diverse (StoppingConsensus.run x s g t v)) : Diverse (learned x s g f t v) := by
  induction t with
  | zero => exact many
  | succ t ih =>
    cases alive : live s (t+1) v with
    | false =>
      rw [StoppingConsensus.stopped_state_frozen x s g t v alive] at many
      simpa only [learned, alive, Bool.false_eq_true, ite_false] using ih (by omega) many
    | true =>
      apply (diverse_iff_witness ..).mpr
      cases stored : (run x s g f (t+1) v).witness with
      | some w => rfl
      | none =>
        obtain ⟨a, ma, b, mb, ne⟩ := many
        have only := quiet_only_own x s g f (t+1) v time alive stored
        exact False.elim (ne ((only a ma).trans (only b mb).symm))

/-! Main-text Lemma 6.9 uses the shared round boundary and common default.
PR 18's `SparseStopping.choice_matches_full` compares choices at every live
boundary through `f+1`. Its `decision_matches_full` compares the deadline
results, including `none` for a stopped process. Its `observation_matches_full`
compares observations for all processes at all times: `none` before `f+1`,
then the decision at that boundary. The default enters only at choice time.

In `SparseTraffic`, `SparseStopping.messages_bound` counts at most `2*n*(n-1)`
actual one-value emits in any prefix, including ports directed to stopped
receivers. The unit of this bound is packets. -/

end DistributedAlgorithms.OptFloodSet
