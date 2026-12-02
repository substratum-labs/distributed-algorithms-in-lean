import DistributedAlgorithms.MutualExclusion.Tournament
import DistributedAlgorithms.MutualExclusion.IndividualTimeBounds
import Mathlib.Tactic.Ring

/-! Timing step infrastructure for Lynch §10.5.3, Theorem 10.19.

This file provides:
- execution PC/turn/flag aliases, `Poll`, `WonAt`, `LowOrPending`, `Schedule`, and `Within`;
- boundary step projection to `Move` and `next_change` from `ProcessTiming`;
- one-step and interval turn persistence while polling, plus `LowOrPending` preservation
  when no opposite turn write occurs;
- exact scan-pass bounds via `unread.card` and `(opponents i k).card ≤ 2^k`, full-round
  bounds, favorable-turn advance with first-advance witnesses, and clearing a pass once all
  opponents are `LowOrPending`. -/
namespace DistributedAlgorithms.MutualExclusion.Tournament

open IOA
open scoped NNReal

variable {h : Nat} {U : Collection (signature h)}

abbrev Run (U : Collection (signature h)) := Path (Config U) (Label (signature h))

variable {P : TaskPartition (closed (machine h) U)} {r : Run U}
    {time : Nat → ℝ≥0} {ℓ c : Duration}

abbrev pc (r : Run U) (s : Nat) : Leaf h → PC h := localPC (r.stateAt s)
abbrev owner (r : Run U) (s : Nat) : Turns h := turns (r.stateAt s)
abbrev flag (r : Run U) (s : Nat) : Flags h := flags (r.stateAt s)

structure Schedule (P : TaskPartition (closed (machine h) U)) (r : Run U)
    (time : Nat → ℝ≥0) (ℓ c : Duration) : Prop where
  run : r.IsExecution (closed (machine h) U)
  steps : ProcessTiming P r time ℓ
  returns : TimedReturns r time c

abbrev Within (time : Nat → ℝ≥0) (s : Nat) (B : ℝ≥0) (target : Nat → Prop) : Prop :=
  ∃ u ≥ s, target u ∧ time u ≤ time s + B

def Poll (k : Level h) (p : PC h) : Prop :=
  (∃ R L, p = .round k (.scan R L)) ∨ p = .round k .testTurn

abbrev WonAt (r : Run U) (i : Leaf h) (k : Level h) (u : Nat) : Prop :=
  pc r u i = next h (k.val + 1)

def LowOrPending (k : Level h) (p : PC h) : Prop :=
  p.flag.val ≤ k.val ∨ p = .round k .setTurn

abbrev PassSteps (k : Level h) : ℝ≥0 := ((2^k.val : Nat) : ℝ≥0) + 1

def HighDuring (r : Run U) (_i : Leaf h) (k : Level h) (R : Finset (Leaf h)) (s u : Nat) : Prop :=
  ∃ b, s ≤ b ∧ b < u ∧ ∃ j ∈ R, k.val < (flag r b j).val

theorem Within.mono {s : Nat} {B₁ B₂ : ℝ≥0} {p q : Nat → Prop}
    (w : Within time s B₁ p) (hB : B₁ ≤ B₂) (hpq : ∀ u ≥ s, p u → q u) :
    Within time s B₂ q := by
  obtain ⟨u, su, hu, due⟩ := w
  exact ⟨u, su, hpq u su hu, due.trans (add_le_add le_rfl hB)⟩

theorem Within.trans {s : Nat} {B₁ B₂ : ℝ≥0} {p q : Nat → Prop}
    (w₁ : Within time s B₁ p) (w₂ : ∀ u ≥ s, p u → Within time u B₂ q) :
    Within time s (B₁ + B₂) q := by
  obtain ⟨u, su, hu, due₁⟩ := w₁
  obtain ⟨v, uv, hv, due₂⟩ := w₂ u su hu
  refine ⟨v, le_trans su uv, hv, ?_⟩
  rw [← add_assoc]
  exact due₂.trans (add_le_add due₁ le_rfl)

theorem Within.first (H : Schedule P r time ℓ c) {s : Nat} {B : ℝ≥0} {target : Nat → Prop}
    (w : Within time s B target) :
    ∃ u, FirstFrom target s u ∧ time u ≤ time s + B := by
  classical
  obtain ⟨u, su, hu, due⟩ := w
  have ex : ∃ k, s ≤ k ∧ target k := ⟨u, su, hu⟩
  have le : Nat.find ex ≤ u := by
    by_contra! lt
    exact Nat.find_min ex lt ⟨su, hu⟩
  exact ⟨Nat.find ex,
    ⟨(Nat.find_spec ex).1, (Nat.find_spec ex).2,
      fun k sk kv hk => Nat.find_min ex kv ⟨sk, hk⟩⟩,
    (H.steps.1.mono le).trans due⟩

theorem inv_at (run : r.IsExecution (closed (machine h) U)) (s : Nat) :
    Invariant (r.stateAt s) :=
  reachable_invariant (reachable_at run s)

theorem flag_eq (run : r.IsExecution (closed (machine h) U)) (s : Nat) (i : Leaf h) :
    flag r s i = (pc r s i).flag :=
  ((inv_at run s).aligned i).1

theorem region_eq (run : r.IsExecution (closed (machine h) U)) (s : Nat) (i : Leaf h) :
    At r s i = (pc r s i).region :=
  ((inv_at run s).aligned i).2

theorem projected (run : r.IsExecution (closed (machine h) U)) (s : Nat) :
    ∃ a, Move a (owner r s) (flag r s) (pc r s a) (pc r (s + 1) a) (owner r (s + 1)) ∧
      ∀ j, j ≠ a → pc r (s + 1) j = pc r s j := by
  cases e : r.events.get? s with
  | none =>
    have same : r.stateAt (s + 1) = r.stateAt s := by simp [Path.stateAt, e]
    refine ⟨⟨0, Nat.pow_pos (by decide)⟩, ?_, fun j _ => by simp only [pc, same]⟩
    simp only [pc, owner, same]
    exact .idle _
  | some ev =>
    obtain ⟨⟨a, op⟩, t⟩ := ev
    have st := run.2 _ _ _ e
    simp only [pc, owner, Path.poststate e]
    exact ⟨a, (simulate_step (inv_at run s).aligned st).1, fun j ne => st.1.2 j ne⟩

theorem access_changes {i : Leaf h} {x} (a : Access i x) {p : PC h}
    (ready : a.ready p) (v : x.Value) : (a.result p v).1 ≠ p := by
  cases a with
  | setFlag k =>
    subst p; simp [Access.result]
  | setTurn k =>
    subst p; simp [Access.result]
  | readFlag k j peer =>
    obtain ⟨R, L, rfl, fresh, _⟩ := ready
    simp only [Access.result, afterRead]
    split_ifs
    · unfold next; split_ifs <;> simp
    · simp
    · intro eq
      simp only [PC.round.injEq, Phase.scan.injEq, true_and] at eq
      rw [← eq.1] at fresh
      exact Finset.notMem_erase j R fresh
  | readTurn k =>
    subst p
    simp only [Access.result]
    split_ifs
    · simp
    · unfold next; split_ifs <;> simp
  | reset =>
    subst p; simp [Access.result]

theorem owned_changes (run : r.IsExecution (closed (machine h) U)) {s : Nat} {i : Leaf h}
    (hit : r.EventAt (Owned i) s) : pc r (s + 1) i ≠ pc r s i := by
  obtain ⟨⟨a, op⟩, t, e, eq, hOwn⟩ := hit
  change a = i at eq
  subst a
  have st := run.2 _ _ _ e
  simp only [pc, Path.poststate e]
  cases op with
  | internal a => exact nomatch a
  | user => cases hOwn
  | port d b =>
    cases d with
    | input => cases hOwn
    | output =>
      obtain ⟨pcStep, _⟩ := st.1.1
      change Reply at b
      cases b with
      | grant =>
        intro same
        have bad := pcStep.2.symm.trans (same.trans pcStep.1)
        cases bad
      | done =>
        intro same
        have bad := pcStep.2.symm.trans (same.trans pcStep.1)
        cases bad
  | access x a =>
    obtain ⟨ready, out, _⟩ := st.1.1
    change Register h at x
    change Access i x at a
    change a.ready (localPC (r.stateAt s) i) at ready
    change (localPC t i, t.1.heap x) =
      a.result (localPC (r.stateAt s) i) ((r.stateAt s).1.heap x) at out
    have post := congrArg Prod.fst out
    change localPC t i = (a.result _ _).1 at post
    rw [post]
    exact access_changes a ready _

/-- Take the first change of an active instruction. Other actors may modify shared
registers before this step, so the resulting `Move` is evaluated at boundary `j`. -/
theorem next_change (run : r.IsExecution (closed (machine h) U))
    (steps : ProcessTiming P r time ℓ) {s : Nat} {i : Leaf h} {p : PC h}
    (start : pc r s i = p) (on : Active p.region) :
    ∃ j ≥ s, (∀ l, s ≤ l → l ≤ j → pc r l i = p) ∧ pc r (j + 1) i ≠ p ∧
      Move i (owner r j) (flag r j) p (pc r (j + 1) i) (owner r (j + 1)) ∧
      time (j + 1) ≤ time s + ℓ.val := by
  classical
  have reg := region_eq run s i
  have active : Active (At r s i) := by
    rw [reg, start]
    exact on
  obtain ⟨b, sb, hit, due⟩ := steps.2 s i active
  have change := owned_changes run hit
  have ex : ∃ k, s ≤ k ∧ pc r k i ≠ p := by
    by_cases hp : pc r b i = p
    · exact ⟨b + 1, by omega, fun eq => change (eq.trans hp.symm)⟩
    · exact ⟨b, sb, hp⟩
  have spec := Nat.find_spec ex
  have first (j) (hj : j < Nat.find ex) := Nat.find_min ex hj
  have strict : s < Nat.find ex := lt_of_le_of_ne spec.1 (fun eq => spec.2 (eq ▸ start))
  have bound : Nat.find ex ≤ b + 1 := by
    by_contra! bad
    have h1 : pc r (b + 1) i = p := by_contra fun h => first _ bad ⟨by omega, h⟩
    have h2 : pc r b i = p := by_contra fun h => first _ (by omega) ⟨sb, h⟩
    exact change (h1.trans h2.symm)
  generalize idx : Nat.find ex = v at *
  cases v with
  | zero => omega
  | succ j =>
    have pre : pc r j i = p := by_contra fun h => first _ (by omega) ⟨by omega, h⟩
    obtain ⟨a, mv, frame⟩ := projected run j
    have eq : i = a := by_contra fun ne => spec.2 ((frame i ne).trans pre)
    subst a
    exact ⟨j, by omega, fun l lo hi => by_contra fun ne => first l (by omega) ⟨lo, ne⟩,
      spec.2, pre ▸ mv, (steps.1.mono bound).trans due⟩

theorem setFlag_move {i : Leaf h} {k : Level h} {o f q u}
    (mv : Move i o f (.round k .setFlag) q u) (diff : q ≠ .round k .setFlag) :
    q = .round k .setTurn ∧ u = o := by
  cases mv with
  | idle => exact (diff rfl).elim
  | publish => exact ⟨rfl, rfl⟩

theorem setTurn_move {i : Leaf h} {k : Level h} {o f q u}
    (mv : Move i o f (.round k .setTurn) q u) (diff : q ≠ .round k .setTurn) :
    q = .round k (.scan (opponents i k) ∅) ∧ u = Function.update o (comp i k) (role i k) := by
  cases mv with
  | idle => exact (diff rfl).elim
  | claim => exact ⟨rfl, rfl⟩

theorem scan_move {i : Leaf h} {k : Level h} {R L o f q u}
    (mv : Move i o f (.round k (.scan R L)) q u) (diff : q ≠ .round k (.scan R L)) :
    u = o ∧ ∃ j ∈ R, j ∈ opponents i k ∧ q = afterRead i k (R.erase j) (sample j k (f j) L) := by
  cases mv with
  | idle => exact (diff rfl).elim
  | read _ _ _ j fresh opp => exact ⟨rfl, j, fresh, opp, rfl⟩

theorem testTurn_move {i : Leaf h} {k : Level h} {o f q u}
    (mv : Move i o f (.round k .testTurn) q u) (diff : q ≠ .round k .testTurn) :
    u = o ∧ (q = next h (k.val + 1) ∨
      (o (comp i k) = role i k ∧ q = .round k (.scan (opponents i k) ∅))) := by
  cases mv with
  | idle => exact (diff rfl).elim
  | retry _ mine => exact ⟨rfl, .inr ⟨mine, rfl⟩⟩
  | pass => exact ⟨rfl, .inl rfl⟩

theorem grant_move {i : Leaf h} {o f q u}
    (mv : Move i o f .grant q u) (diff : q ≠ .grant) :
    q = .critical ∧ u = o := by
  cases mv with
  | idle => exact (diff rfl).elim
  | grant => exact ⟨rfl, rfl⟩

theorem reset_move {i : Leaf h} {o f q u}
    (mv : Move i o f .reset q u) (diff : q ≠ .reset) :
    q = .done ∧ u = o := by
  cases mv with
  | idle => exact (diff rfl).elim
  | reset => exact ⟨rfl, rfl⟩

theorem done_move {i : Leaf h} {o f q u}
    (mv : Move i o f .done q u) (diff : q ≠ .done) :
    q = .rem ∧ u = o := by
  cases mv with
  | idle => exact (diff rfl).elim
  | done => exact ⟨rfl, rfl⟩

theorem step_setFlag (H : Schedule P r time ℓ c) {s : Nat} {i : Leaf h} {k : Level h}
    (start : pc r s i = .round k .setFlag) :
    Within time s ℓ.val (fun u => pc r u i = .round k .setTurn) := by
  obtain ⟨b, sb, _, diff, mv, due⟩ := next_change H.run H.steps start (.inl rfl)
  exact ⟨b + 1, by omega, (setFlag_move mv diff).1, due⟩

theorem step_setTurn (H : Schedule P r time ℓ c) {s : Nat} {i : Leaf h} {k : Level h}
    (start : pc r s i = .round k .setTurn) :
    Within time s ℓ.val (fun u =>
      pc r u i = .round k (.scan (opponents i k) ∅) ∧ owner r u (comp i k) = role i k) := by
  obtain ⟨b, sb, _, diff, mv, due⟩ := next_change H.run H.steps start (.inl rfl)
  obtain ⟨hpc, hturn⟩ := setTurn_move mv diff
  exact ⟨b + 1, by omega, ⟨hpc, by rw [hturn, Function.update_self]⟩, due⟩

theorem step_grant (H : Schedule P r time ℓ c) {s : Nat} {i : Leaf h}
    (start : pc r s i = .grant) :
    Within time s ℓ.val (fun u => pc r u i = .critical) := by
  obtain ⟨b, sb, _, diff, mv, due⟩ := next_change H.run H.steps start (.inl rfl)
  exact ⟨b + 1, by omega, (grant_move mv diff).1, due⟩

theorem step_reset (H : Schedule P r time ℓ c) {s : Nat} {i : Leaf h}
    (start : pc r s i = .reset) :
    Within time s ℓ.val (fun u => pc r u i = .done) := by
  obtain ⟨b, sb, _, diff, mv, due⟩ := next_change H.run H.steps start (.inr rfl)
  exact ⟨b + 1, by omega, (reset_move mv diff).1, due⟩

theorem step_done (H : Schedule P r time ℓ c) {s : Nat} {i : Leaf h}
    (start : pc r s i = .done) :
    Within time s ℓ.val (fun u => pc r u i = .rem) := by
  obtain ⟨b, sb, _, diff, mv, due⟩ := next_change H.run H.steps start (.inr rfl)
  exact ⟨b + 1, by omega, (done_move mv diff).1, due⟩

theorem poll_status_ne_outside {k : Level h} {p : PC h} (hp : Poll k p) :
    status k p ≠ .outside := by
  rcases hp with ⟨R, L, rfl⟩ | rfl <;> simp [status, Phase.status]

theorem poll_ne_setTurn {k : Level h} {p : PC h} (hp : Poll k p) :
    p ≠ .round k .setTurn := by
  rcases hp with ⟨R, L, rfl⟩ | rfl <;> simp

theorem polling_move {i : Leaf h} {k : Level h} {o f p q u}
    (mv : Move i o f p q u) (hp : Poll k p) :
    (Poll k q ∨ q = next h (k.val + 1)) ∧ u = o := by
  rcases hp with ⟨R, L, rfl⟩ | rfl
  · cases mv with
    | idle => exact ⟨.inl (.inl ⟨R, L, rfl⟩), rfl⟩
    | read _ _ _ _ _ _ =>
      refine ⟨?_, rfl⟩
      unfold afterRead
      split_ifs
      · exact .inr rfl
      · exact .inl (.inr rfl)
      · exact .inl (.inl ⟨_, _, rfl⟩)
  · cases mv with
    | idle => exact ⟨.inl (.inr rfl), rfl⟩
    | retry => exact ⟨.inl (.inl ⟨_, _, rfl⟩), rfl⟩
    | pass => exact ⟨.inr rfl, rfl⟩

/-- Local one-step turn persistence while `i` is polling at level `k`. Only a claim at the
same node can write `role i k`, and `side_unique_of_history` then forces `actor = i`,
contradicting `Poll` versus `setTurn`. -/
theorem poll_turn_step {s : Config U} (inv : Invariant s) {i a : Leaf h} {k : Level h}
    {p q u} (pre : localPC s a = p) (mv : Move a (turns s) (flags s) p q u)
    (poll : Poll k (localPC s i)) (favor : turns s (comp i k) ≠ role i k) :
    u (comp i k) ≠ role i k := by
  cases mv with
  | claim l =>
    by_cases node : comp i k = comp a l
    · have lk : k = l := congrArg Node.level node
      subst l
      rw [node, Function.update_self]
      intro sameRole
      have ai : a = i := side_unique_of_history s inv.history k a i node.symm sameRole
        (by simp [view, pre, status, Phase.status]) (poll_status_ne_outside poll)
      subst a
      exact poll_ne_setTurn poll pre
    · rw [Function.update_of_ne node]
      exact favor
  | _ => exact favor

theorem turn_persists_while_polling (run : r.IsExecution (closed (machine h) U)) {s u : Nat}
    {i : Leaf h} {k : Level h} (su : s ≤ u)
    (polling : ∀ b, s ≤ b → b < u → Poll k (pc r b i))
    (favor : owner r s (comp i k) ≠ role i k) :
    owner r u (comp i k) ≠ role i k := by
  induction su with
  | refl => exact favor
  | @step b sb ih =>
    have favB := ih (fun l lo hi => polling l lo (Nat.lt_succ_of_lt hi))
    have waitB := polling b sb (Nat.lt_succ_self b)
    obtain ⟨a, mv, _⟩ := projected run b
    exact poll_turn_step (inv_at run b) rfl mv waitB favB

theorem polling_interval (run : r.IsExecution (closed (machine h) U)) {s u : Nat} {i : Leaf h}
    {k : Level h} (start : Poll k (pc r s i)) (su : s ≤ u)
    (miss : ∀ b, s ≤ b → b ≤ u → ¬ WonAt r i k b) :
    Poll k (pc r u i) ∧ (owner r s (comp i k) ≠ role i k → owner r u (comp i k) ≠ role i k) := by
  induction su with
  | refl => exact ⟨start, id⟩
  | @step b sb ih =>
    obtain ⟨wait, favor⟩ := ih (fun l lo hi => miss l lo (by omega))
    obtain ⟨a, mv, frame⟩ := projected run b
    have turnKeep : owner r s (comp i k) ≠ role i k → owner r (b + 1) (comp i k) ≠ role i k :=
      fun h => poll_turn_step (inv_at run b) rfl mv wait (favor h)
    by_cases eq : a = i
    · subst a
      obtain ⟨post, _⟩ := polling_move mv wait
      exact ⟨post.resolve_right (miss (b + 1) (Nat.le_succ_of_le sb) le_rfl), turnKeep⟩
    · exact ⟨by rw [frame i (Ne.symm eq)]; exact wait, turnKeep⟩

theorem lowOrPending_iff (k : Level h) (p : PC h) :
    LowOrPending k p ↔ ¬ ActiveAt (status k p) := by
  cases p with
  | rem | done => simp [LowOrPending, PC.flag, status, ActiveAt]
  | grant | critical | reset =>
    constructor
    · rintro (h | h)
      · simp only [PC.flag, Fin.val_last] at h; have := k.isLt; omega
      · cases h
    · intro h; exact (h trivial).elim
  | round l ph =>
    cases ph with
    | setFlag =>
      simp only [LowOrPending, PC.flag, status, focus, Phase.status, Fin.val_castSucc]
      split_ifs with hlt heq
      · constructor
        · rintro (h | h)
          · simp only [Fin.lt_def] at hlt; omega
          · cases h
        · intro h; exact (h trivial).elim
      · subst heq; simp [ActiveAt]
      · simp only [Fin.lt_def] at hlt
        have hlk : l.val ≤ k.val := by omega
        simp [ActiveAt, hlk]
    | setTurn =>
      simp only [LowOrPending, PC.flag, status, focus, Phase.status, Fin.val_succ]
      split_ifs with hlt heq
      · constructor
        · rintro (h | h)
          · simp only [Fin.lt_def] at hlt; omega
          · cases h; simp only [Fin.lt_def] at hlt; omega
        · intro h; exact (h trivial).elim
      · subst heq; simp [ActiveAt]
      · simp only [Fin.lt_def] at hlt
        have hne : k.val ≠ l.val := fun eq => heq (Fin.ext eq)
        have hlk : l.val + 1 ≤ k.val := by omega
        simp [ActiveAt, hlk]
    | scan R L =>
      simp only [LowOrPending, PC.flag, status, focus, Phase.status, Fin.val_succ]
      split_ifs with hlt heq
      · constructor
        · rintro (h | h)
          · simp only [Fin.lt_def] at hlt; omega
          · cases h
        · intro h; exact (h trivial).elim
      · subst heq
        constructor
        · rintro (h | h)
          · omega
          · cases h
        · intro h; exact (h trivial).elim
      · simp only [Fin.lt_def] at hlt
        have hne : k.val ≠ l.val := fun eq => heq (Fin.ext eq)
        have hlk : l.val + 1 ≤ k.val := by omega
        simp [ActiveAt, hlk]
    | testTurn =>
      simp only [LowOrPending, PC.flag, status, focus, Phase.status, Fin.val_succ]
      split_ifs with hlt heq
      · constructor
        · rintro (h | h)
          · simp only [Fin.lt_def] at hlt; omega
          · cases h
        · intro h; exact (h trivial).elim
      · subst heq
        constructor
        · rintro (h | h)
          · omega
          · cases h
        · intro h; exact (h trivial).elim
      · simp only [Fin.lt_def] at hlt
        have hne : k.val ≠ l.val := fun eq => heq (Fin.ext eq)
        have hlk : l.val + 1 ≤ k.val := by omega
        simp [ActiveAt, hlk]

/-- Once an opponent is low or pending at level `k`, it can only become active at `k`
by executing `claim k`, which flips the node's turn away from `role i k`. -/
theorem lowOrPending_step {i j : Leaf h} {k : Level h} {o f p q u}
    (mv : Move j o f p q u) (opp : j ∈ opponents i k)
    (hp : LowOrPending k p) (noFlip : u (comp i k) = role i k) :
    LowOrPending k q := by
  rw [lowOrPending_iff] at hp ⊢
  cases mv with
  | idle => exact hp
  | request =>
    rw [status_next k (Nat.zero_le h)]
    simp [ActiveAt]
  | publish l =>
    by_cases hlt : k < l
    · exact (hp (by simp [status, focus, hlt, ActiveAt])).elim
    · by_cases heq : k = l
      · subst heq; simp [status, Phase.status, ActiveAt]
      · simp [status, focus, hlt, heq, ActiveAt]
  | claim l =>
    by_cases hlt : k < l
    · exact (hp (by simp [status, focus, hlt, ActiveAt])).elim
    · by_cases heq : k = l
      · subst heq
        obtain ⟨same, diff⟩ := mem_opponents.mp opp
        rw [← same, Function.update_self] at noFlip
        exact (diff noFlip).elim
      · simp [status, focus, hlt, heq, ActiveAt]
  | read l R L b _ _ =>
    have hlt : ¬ k < l := fun h => hp (by simp [status, focus, h, ActiveAt])
    have heq : k ≠ l := fun eq => hp (show ActiveAt (focus k l (.scanning L)) by
      rw [← eq, focus_self]
      trivial)
    have h1 : ¬ k.val < l.val := hlt
    have h2 : k.val ≠ l.val := fun eq => heq (Fin.ext eq)
    unfold afterRead
    split_ifs
    · rw [status_next k l.isLt]
      simp [show ¬ k.val < l.val + 1 by omega, ActiveAt]
    · simp [status, focus, hlt, heq, ActiveAt]
    · simp [status, focus, hlt, heq, ActiveAt]
  | retry l _ =>
    have hlt : ¬ k < l := fun h => hp (by simp [status, focus, h, ActiveAt])
    have heq : k ≠ l := fun eq => hp (show ActiveAt (focus k l .waiting) by
      rw [← eq, focus_self]
      trivial)
    simp [status, focus, hlt, heq, ActiveAt]
  | pass l _ =>
    have hlt : ¬ k < l := fun h => hp (by simp [status, focus, h, ActiveAt])
    have heq : k ≠ l := fun eq => hp (show ActiveAt (focus k l .waiting) by
      rw [← eq, focus_self]
      trivial)
    have h1 : ¬ k.val < l.val := hlt
    have h2 : k.val ≠ l.val := fun eq => heq (Fin.ext eq)
    rw [status_next k l.isLt]
    simp [show ¬ k.val < l.val + 1 by omega, ActiveAt]
  | grant | release => exact (hp (by simp [status, ActiveAt])).elim
  | reset | done => simp [status, ActiveAt]

theorem lowOrPending_interval (run : r.IsExecution (closed (machine h) U))
    {s u : Nat} {i j : Leaf h} {k : Level h} (opp : j ∈ opponents i k) (su : s ≤ u)
    (start : LowOrPending k (pc r s j))
    (noFlip : ∀ b, s ≤ b → b < u → owner r (b + 1) (comp i k) = role i k) :
    LowOrPending k (pc r u j) := by
  induction su with
  | refl => exact start
  | @step b sb ih =>
    have pre := ih (fun l lo hi => noFlip l lo (Nat.lt_succ_of_lt hi))
    obtain ⟨a, mv, frame⟩ := projected run b
    by_cases eq : a = j
    · subst a
      exact lowOrPending_step mv opp pre (noFlip b sb (Nat.lt_succ_self b))
    · rw [frame j (Ne.symm eq)]
      exact pre

theorem lowOrPending_while_polling (run : r.IsExecution (closed (machine h) U))
    {s u : Nat} {i j : Leaf h} {k : Level h} (opp : j ∈ opponents i k) (su : s ≤ u)
    (polling : ∀ b, s ≤ b → b < u → Poll k (pc r b i))
    (start : LowOrPending k (pc r s j))
    (stillMine : owner r u (comp i k) = role i k) :
    LowOrPending k (pc r u j) := by
  apply lowOrPending_interval run opp su start
  intro b sb bu
  by_contra fav
  have bad := turn_persists_while_polling run (by omega : b + 1 ≤ u)
    (fun l lo hi => polling l (by omega) hi) fav
  exact bad stillMine

theorem pending_of_lowOrPending_high (run : r.IsExecution (closed (machine h) U))
    {s : Nat} {j : Leaf h} {k : Level h}
    (hp : LowOrPending k (pc r s j)) (high : k.val < (flag r s j).val) :
    pc r s j = .round k .setTurn := by
  rcases hp with low | pend
  · rw [flag_eq run s j] at high
    omega
  · exact pend

theorem pending_flips_turn (H : Schedule P r time ℓ c) {s : Nat} {i j : Leaf h} {k : Level h}
    (opp : j ∈ opponents i k) (pend : pc r s j = .round k .setTurn) :
    Within time s ℓ.val (fun u => owner r u (comp i k) ≠ role i k) := by
  obtain ⟨b, sb, _, diff, mv, due⟩ := next_change H.run H.steps pend (.inl rfl)
  obtain ⟨_, hturn⟩ := setTurn_move mv diff
  obtain ⟨same, neRole⟩ := mem_opponents.mp opp
  refine ⟨b + 1, by omega, ?_, due⟩
  change owner r (b + 1) (comp i k) ≠ role i k
  rw [hturn, ← same, Function.update_self]
  exact neRole

theorem opponents_card_le (i : Leaf h) (k : Level h) : (opponents i k).card ≤ 2^k.val := by
  let f : Leaf h → Fin (2^k.val) :=
    fun j => ⟨j.val % 2^k.val, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
  have inj : Set.InjOn f (opponents i k) := by
    intro a ha b hb eq
    obtain ⟨ca, ra⟩ := mem_opponents.mp (Finset.mem_coe.mp ha)
    obtain ⟨cb, rb⟩ := mem_opponents.mp (Finset.mem_coe.mp hb)
    have sameNode : comp a k = comp b k := ca.trans cb.symm
    have sameRole : role a k = role b k := by
      have ha2 := (role a k).isLt
      have hb2 := (role b k).isLt
      have hi2 := (role i k).isLt
      have hra : (role a k).val ≠ (role i k).val := fun h => ra (Fin.ext h)
      have hrb : (role b k).val ≠ (role i k).val := fun h => rb (Fin.ext h)
      exact Fin.ext (by omega)
    have hdiv : a.val / 2^k.val = b.val / 2^k.val := same_child sameNode sameRole
    have hmod : a.val % 2^k.val = b.val % 2^k.val := congrArg Fin.val eq
    have ha_eq := Nat.div_add_mod a.val (2^k.val)
    have hb_eq := Nat.div_add_mod b.val (2^k.val)
    rw [hdiv, hmod] at ha_eq
    exact Fin.ext (ha_eq.symm.trans hb_eq)
  have hle : ((opponents i k).image f).card ≤ 2^k.val := by
    simpa using ((opponents i k).image f).card_le_univ
  rwa [Finset.card_image_of_injOn inj] at hle

theorem passSteps_le_global (k : Level h) : PassSteps k ≤ ((2^h : Nat) : ℝ≥0) + 1 :=
  add_le_add (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt k.isLt))) le_rfl

theorem notMem_sample {j w : Leaf h} {k : Level h} {v : Fin (h + 1)} {L : Finset (Leaf h)}
    (h : w ∉ sample j k v L) :
    w ∉ L ∧ (w = j → k.val < v.val) := by
  unfold sample at h
  split_ifs at h with hle
  · refine ⟨fun hw => h (Finset.mem_insert.mpr (.inr hw)), fun eq => ?_⟩
    subst eq
    exact (h (Finset.mem_insert.mpr (.inl rfl))).elim
  · exact ⟨h, fun _ => by omega⟩

private theorem scan_pass_aux (H : Schedule P r time ℓ c) (n : Nat) {s : Nat} {i : Leaf h}
    {k : Level h} {R L : Finset (Leaf h)}
    (start : pc r s i = .round k (.scan R L)) (hcard : R.card ≤ n) :
    Within time s ((R.card : ℝ≥0) * ℓ.val) (fun u =>
      WonAt r i k u ∨
      (pc r u i = .round k .testTurn ∧
        ((∃ w ∈ opponents i k, w ∉ R ∧ w ∉ L) ∨ HighDuring r i k R s u))) := by
  induction n generalizing s R L with
  | zero =>
    have ok := (inv_at H.run s).scan i
    change ScanOK i (pc r s i) at ok
    rw [start] at ok
    have hpos := Finset.card_pos.mpr ok.1
    omega
  | succ n ih =>
    obtain ⟨b, sb, _, diff, mv, due⟩ := next_change H.run H.steps start (.inl rfl)
    obtain ⟨_, j, fresh, _, post⟩ := scan_move mv diff
    have hsz : R.card = (R.erase j).card + 1 := by
      have h1 := Finset.card_erase_of_mem fresh
      have h2 := Finset.card_pos.mpr ⟨j, fresh⟩
      omega
    have hcast : (R.card : ℝ≥0) * ℓ.val = ℓ.val + ((R.erase j).card : ℝ≥0) * ℓ.val := by
      rw [hsz, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    have stepBound : time (b + 1) ≤ time s + (R.card : ℝ≥0) * ℓ.val := by
      rw [hcast, ← add_assoc]
      exact due.trans (le_add_of_nonneg_right zero_le)
    unfold afterRead at post
    split_ifs at post with hempty hsub
    · exact ⟨b + 1, by omega, .inl post, stepBound⟩
    · have ⟨w, hwOpp, hwNot⟩ :
          ∃ w ∈ opponents i k, w ∉ sample j k (flag r b j) L := by
        by_contra! all
        exact hsub (fun x hx => all x hx)
      obtain ⟨hwL, hwHigh⟩ := notMem_sample hwNot
      refine ⟨b + 1, by omega, .inr ⟨post, ?_⟩, stepBound⟩
      by_cases eq : w = j
      · exact .inr ⟨b, sb, Nat.lt_succ_self b, j, fresh, hwHigh eq⟩
      · refine .inl ⟨w, hwOpp, ?_, hwL⟩
        intro hwR
        have hmem : w ∈ R.erase j := Finset.mem_erase.mpr ⟨eq, hwR⟩
        rw [hempty] at hmem
        exact Finset.notMem_empty w hmem
    · obtain ⟨u, bu, res, finish⟩ := ih post (by omega)
      have totalBound : time u ≤ time s + (R.card : ℝ≥0) * ℓ.val := by
        rw [hcast, ← add_assoc]
        exact finish.trans (add_le_add due le_rfl)
      refine ⟨u, by omega, ?_, totalBound⟩
      rcases res with win | ⟨atTurn, ⟨w, hwOpp, hwNotR, hwNotL⟩ | ⟨b', bb', b'u, j', hj', high'⟩⟩
      · exact .inl win
      · refine .inr ⟨atTurn, ?_⟩
        obtain ⟨hwL, hwHigh⟩ := notMem_sample hwNotL
        by_cases eq : w = j
        · exact .inr ⟨b, sb, by omega, j, fresh, hwHigh eq⟩
        · exact .inl ⟨w, hwOpp, fun hwR => hwNotR (Finset.mem_erase.mpr ⟨eq, hwR⟩), hwL⟩
      · exact .inr ⟨atTurn, .inr ⟨b', by omega, b'u, j', Finset.mem_of_mem_erase hj', high'⟩⟩

theorem scan_pass (H : Schedule P r time ℓ c) {s : Nat} {i : Leaf h} {k : Level h}
    {R L : Finset (Leaf h)} (start : pc r s i = .round k (.scan R L)) :
    Within time s ((R.card : ℝ≥0) * ℓ.val) (fun u =>
      WonAt r i k u ∨
      (pc r u i = .round k .testTurn ∧
        ((∃ w ∈ opponents i k, w ∉ R ∧ w ∉ L) ∨ HighDuring r i k R s u))) :=
  scan_pass_aux H R.card start le_rfl

theorem scan_card_le (run : r.IsExecution (closed (machine h) U)) {s : Nat} {i : Leaf h}
    {k : Level h} {R L : Finset (Leaf h)} (start : pc r s i = .round k (.scan R L)) :
    R.card ≤ 2^k.val := by
  have ok := (inv_at run s).scan i
  change ScanOK i (pc r s i) at ok
  rw [start] at ok
  exact (Finset.card_le_card ok.2.1).trans (opponents_card_le i k)

theorem fresh_scan_pass (H : Schedule P r time ℓ c) {s : Nat} {i : Leaf h} {k : Level h}
    (start : pc r s i = .round k (.scan (opponents i k) ∅)) :
    Within time s (((2^k.val : Nat) : ℝ≥0) * ℓ.val) (fun u =>
      WonAt r i k u ∨ (pc r u i = .round k .testTurn ∧ HighDuring r i k (opponents i k) s u)) := by
  have hcard : ((opponents i k).card : ℝ≥0) ≤ ((2^k.val : Nat) : ℝ≥0) :=
    Nat.cast_le.mpr (opponents_card_le i k)
  refine (scan_pass H start).mono (mul_le_mul_of_nonneg_right hcard zero_le) ?_
  intro u _ res
  rcases res with win | ⟨atTurn, ⟨w, hwOpp, hwNotR, _⟩ | high⟩
  · exact .inl win
  · exact (hwNotR hwOpp).elim
  · exact .inr ⟨atTurn, high⟩

/-- One polling pass from any scan or turn test either advances to `next h (k+1)` or
observes `owner = role i k` at `testTurn` and starts a fresh scan. -/
theorem poll_pass (H : Schedule P r time ℓ c) {s : Nat} {i : Leaf h} {k : Level h}
    (start : Poll k (pc r s i)) :
    Within time s (PassSteps k * ℓ.val) (fun u =>
      WonAt r i k u ∨
      (owner r u (comp i k) = role i k ∧ pc r u i = .round k (.scan (opponents i k) ∅))) := by
  have fromTest {b : Nat} (sb : s ≤ b) (atTurn : pc r b i = .round k .testTurn)
      (bound : time b ≤ time s + ((2^k.val : Nat) : ℝ≥0) * ℓ.val) :
      Within time s (PassSteps k * ℓ.val) (fun u =>
        WonAt r i k u ∨
        (owner r u (comp i k) = role i k ∧ pc r u i = .round k (.scan (opponents i k) ∅))) := by
    obtain ⟨j, bj, _, diff, mv, due⟩ := next_change H.run H.steps atTurn (.inl rfl)
    have endDue : time (j + 1) ≤ time s + PassSteps k * ℓ.val := by
      have hpass : PassSteps k * ℓ.val = ((2^k.val : Nat) : ℝ≥0) * ℓ.val + ℓ.val := by
        simp only [PassSteps, add_mul, one_mul]
      rw [hpass, ← add_assoc]
      exact due.trans (add_le_add bound le_rfl)
    obtain ⟨hturn, win | ⟨mine, fresh⟩⟩ := testTurn_move mv diff
    · exact ⟨j + 1, by omega, .inl win, endDue⟩
    · exact ⟨j + 1, by omega, .inr ⟨by rw [hturn]; exact mine, fresh⟩, endDue⟩
  rcases start with ⟨R, L, atScan⟩ | atTurn
  · have hcard : (R.card : ℝ≥0) ≤ ((2^k.val : Nat) : ℝ≥0) :=
      Nat.cast_le.mpr (scan_card_le H.run atScan)
    obtain ⟨u, su, win | ⟨atTurn, _⟩, due⟩ :=
      (scan_pass H atScan).mono (mul_le_mul_of_nonneg_right hcard zero_le) (fun _ _ h => h)
    · refine ⟨u, su, .inl win, due.trans ?_⟩
      have hpass : ((2^k.val : Nat) : ℝ≥0) * ℓ.val ≤ PassSteps k * ℓ.val := by
        simp only [PassSteps, add_mul, one_mul]
        exact le_add_of_nonneg_right zero_le
      exact add_le_add le_rfl hpass
    · exact fromTest su atTurn due
  · exact fromTest le_rfl atTurn (le_add_of_nonneg_right zero_le)

theorem poll_round_end (H : Schedule P r time ℓ c) {s : Nat} {i : Leaf h} {k : Level h}
    (start : Poll k (pc r s i)) :
    Within time s (PassSteps k * ℓ.val) (fun u => WonAt r i k u ∨ owner r u (comp i k) = role i k) :=
  (poll_pass H start).mono le_rfl fun _ _ h => by
    rcases h with win | ⟨mine, _⟩
    · exact .inl win
    · exact .inr mine

/-- A favorable turn while polling guarantees advancement within a single pass. -/
theorem favorable (H : Schedule P r time ℓ c) {s : Nat} {i : Leaf h} {k : Level h}
    (start : Poll k (pc r s i)) (other : owner r s (comp i k) ≠ role i k) :
    Within time s (PassSteps k * ℓ.val) (WonAt r i k) := by
  obtain ⟨u, su, win | mine, due⟩ := poll_round_end H start
  · exact ⟨u, su, win, due⟩
  · by_contra no
    exact (polling_interval H.run start su (fun b sb bu hit =>
      no ⟨b, sb, hit, (H.steps.1.mono bu).trans due⟩)).2 other mine

theorem favorable_first (H : Schedule P r time ℓ c) {s : Nat} {i : Leaf h} {k : Level h}
    (start : Poll k (pc r s i)) (other : owner r s (comp i k) ≠ role i k) :
    ∃ u, FirstFrom (WonAt r i k) s u ∧ time u ≤ time s + PassSteps k * ℓ.val :=
  (favorable H start other).first H

theorem win_from_poll_and_flip (H : Schedule P r time ℓ c) {s t : Nat} {i : Leaf h}
    {k : Level h} {B : ℝ≥0} (start : Poll k (pc r s i)) (st : s ≤ t)
    (dueT : time t ≤ time s + B) (favT : owner r t (comp i k) ≠ role i k) :
    Within time s (B + PassSteps k * ℓ.val) (WonAt r i k) := by
  by_cases hwin : ∃ w, s ≤ w ∧ w ≤ t ∧ WonAt r i k w
  · obtain ⟨w, sw, wt, winW⟩ := hwin
    exact ⟨w, sw, winW,
      ((H.steps.1.mono wt).trans dueT).trans (add_le_add le_rfl (le_add_of_nonneg_right zero_le))⟩
  · have miss : ∀ w, s ≤ w → w ≤ t → ¬ WonAt r i k w :=
      fun w sw wt hit => hwin ⟨w, sw, wt, hit⟩
    have pollT : Poll k (pc r t i) := (polling_interval H.run start st miss).1
    obtain ⟨v, tv, winV, dueV⟩ := favorable H pollT favT
    refine ⟨v, le_trans st tv, winV, ?_⟩
    rw [← add_assoc]
    exact dueV.trans (add_le_add dueT le_rfl)

/-- Starting from a fresh scan once all opponents are low or pending, either the scan wins
directly or a high flag forces an opposing `setTurn` flip within `ℓ`, after which one pass wins. -/
theorem fresh_scan_of_all_lowOrPending (H : Schedule P r time ℓ c) {s : Nat} {i : Leaf h}
    {k : Level h} (start : pc r s i = .round k (.scan (opponents i k) ∅))
    (allLow : ∀ j ∈ opponents i k, LowOrPending k (pc r s j)) :
    Within time s ((2 * PassSteps k) * ℓ.val) (WonAt r i k) := by
  have h2 : (2 * PassSteps k) * ℓ.val = PassSteps k * ℓ.val + PassSteps k * ℓ.val := by ring
  have hle1 : ((2^k.val : Nat) : ℝ≥0) * ℓ.val ≤ PassSteps k * ℓ.val := by
    simp only [PassSteps, add_mul, one_mul]
    exact le_add_of_nonneg_right zero_le
  obtain ⟨u, su, win | ⟨_, b, sb, bu, j, jOpp, high⟩, dueU⟩ := fresh_scan_pass H start
  · refine ⟨u, su, win, dueU.trans (add_le_add le_rfl ?_)⟩
    rw [h2]
    exact hle1.trans (le_add_of_nonneg_right zero_le)
  · have dueB : time b ≤ time s + ((2^k.val : Nat) : ℝ≥0) * ℓ.val :=
      (H.steps.1.mono (Nat.le_of_lt bu)).trans dueU
    by_cases hflip : ∃ t, s ≤ t ∧ t ≤ b ∧ owner r t (comp i k) ≠ role i k
    · obtain ⟨t, st, tb, favT⟩ := hflip
      have dueT : time t ≤ time s + PassSteps k * ℓ.val :=
        ((H.steps.1.mono tb).trans dueB).trans (add_le_add le_rfl hle1)
      rw [h2]
      exact win_from_poll_and_flip H (.inl ⟨_, _, start⟩) st dueT favT
    · have noFlip : ∀ m, s ≤ m → m < b → owner r (m + 1) (comp i k) = role i k := by
        intro m sm mb
        by_contra fav
        exact hflip ⟨m + 1, by omega, by omega, fav⟩
      have lowB : LowOrPending k (pc r b j) :=
        lowOrPending_interval H.run jOpp sb (allLow j jOpp) noFlip
      have pendB : pc r b j = .round k .setTurn :=
        pending_of_lowOrPending_high H.run lowB high
      obtain ⟨v, bv, favV, dueV⟩ := pending_flips_turn H jOpp pendB
      have dueVS : time v ≤ time s + PassSteps k * ℓ.val := by
        have hpass : PassSteps k * ℓ.val = ((2^k.val : Nat) : ℝ≥0) * ℓ.val + ℓ.val := by
          simp only [PassSteps, add_mul, one_mul]
        rw [hpass, ← add_assoc]
        exact dueV.trans (add_le_add dueB le_rfl)
      rw [h2]
      exact win_from_poll_and_flip H (.inl ⟨_, _, start⟩) (le_trans sb bv) dueVS favV

/-- From any polling state (including a stale partial scan), once all opponents are low or
pending, `i` finishes at most one stale pass and then advances within two fresh passes. -/
theorem poll_of_all_lowOrPending (H : Schedule P r time ℓ c) {s : Nat} {i : Leaf h}
    {k : Level h} (start : Poll k (pc r s i))
    (allLow : ∀ j ∈ opponents i k, LowOrPending k (pc r s j)) :
    Within time s ((3 * PassSteps k) * ℓ.val) (WonAt r i k) := by
  have h3 : (3 * PassSteps k) * ℓ.val = PassSteps k * ℓ.val + (2 * PassSteps k) * ℓ.val := by ring
  obtain ⟨u, su, win | ⟨_, fresh⟩, dueU⟩ := poll_pass H start
  · refine ⟨u, su, win, dueU.trans (add_le_add le_rfl ?_)⟩
    rw [h3]
    exact le_add_of_nonneg_right zero_le
  · by_cases hflip : ∃ t, s ≤ t ∧ t ≤ u ∧ owner r t (comp i k) ≠ role i k
    · obtain ⟨t, st, tu, favT⟩ := hflip
      have dueT : time t ≤ time s + PassSteps k * ℓ.val := (H.steps.1.mono tu).trans dueU
      refine (win_from_poll_and_flip H start st dueT favT).mono ?_ (fun _ _ h => h)
      have heq : (3 * PassSteps k) * ℓ.val =
          (PassSteps k * ℓ.val + PassSteps k * ℓ.val) + PassSteps k * ℓ.val := by ring
      rw [heq]
      exact le_add_of_nonneg_right zero_le
    · have noFlip : ∀ m, s ≤ m → m < u → owner r (m + 1) (comp i k) = role i k := by
        intro m sm mu
        by_contra fav
        exact hflip ⟨m + 1, by omega, by omega, fav⟩
      have allLowU : ∀ j ∈ opponents i k, LowOrPending k (pc r u j) :=
        fun j jOpp => lowOrPending_interval H.run jOpp su (allLow j jOpp) noFlip
      obtain ⟨v, uv, winV, dueV⟩ := fresh_scan_of_all_lowOrPending H fresh allLowU
      refine ⟨v, le_trans su uv, winV, ?_⟩
      rw [h3, ← add_assoc]
      exact dueV.trans (add_le_add dueU le_rfl)

end DistributedAlgorithms.MutualExclusion.Tournament
