import DistributedAlgorithms.CommitTemporal
import DistributedAlgorithms.StoppingRounds

/-! # Atomic commitment lower bounds

Nancy A. Lynch, *Distributed Algorithms* (1996), §7.3.1, p. 183, and
§7.3.4, pp. 190–192. True represents a yes vote or a commit decision.
Boundary zero precedes all communication.
-/

namespace DistributedAlgorithms.CommitLowerBounds

open StoppingRounds (Program Execution event run arrival stopped)
open StoppingConsensus (live emitted)
open CommitTemporal

universe u v
variable {n : Nat} {S : Type u} {M : Type v} (P : Program n S M)

/-- Safety compares actual decision events, even when either decider stops later.
Only a failure-free run with unanimous yes is required to exclude abort. -/
structure Safety : Prop where
  agreement : ∀ (e : Execution n) i j k l a b,
    event P e k i = some a → event P e l j = some b → a = b
  commitRequiresYes : ∀ (e : Execution n) i k, event P e k i = some true → ∀ s, e.input s = true
  cleanYes : ∀ (e : Execution n), (∀ s, e.input s = true) → (∀ s, e.stop s = none) →
    ∀ i k b, event P e k i = some b → b = true

def WeakTermination : Prop := ∀ (e : Execution n), (∀ i, e.stop i = none) →
  ∀ i, ∃ k b, event P e k i = some b

def StrongTermination : Prop := ∀ (e : Execution n) i, e.stop i = none →
  ∃ k b, event P e k i = some b

/-- The two failure-free constant inputs give precisely the validity endpoints
used by the stopping-consensus round bound. -/
theorem strong_solves (safe : Safety P) (strong : StrongTermination P) (f : Nat) :
    StoppingRounds.Solves P f where
  agreement e _ i j _ _ := safe.agreement e i j
  validity e a uniform clean i k b he := by
    cases a with
    | true => exact safe.cleanYes e uniform clean i k b he
    | false =>
      cases b with
      | false => rfl
      | true => exact (safe.commitRequiresYes e i k he i).symm.trans (uniform i)
  termination e _ := strong e

/-- Some permanent survivor sees no decision through boundary f. Its eventual
decision therefore takes at least f+1 rounds from initialization. -/
theorem strong_round_lower_bound (safe : Safety P) (strong : StrongTermination P)
    {f : Nat} (hn : f+2 ≤ n) :
    ∃ (e : Execution n) (i : Fin n), (stopped e.stop).length ≤ f ∧ e.stop i = none ∧
      (∀ t ≤ f, event P e t i = none) ∧ ∃ k b, f+1 ≤ k ∧ event P e k i = some b := by
  obtain ⟨e, i, budget, alive, empty⟩ :=
    StoppingRounds.stopping_round_lower_bound P hn (strong_solves P safe strong f)
  have early := (StoppingRounds.latch_none_iff P e f i).mp empty
  obtain ⟨k, b, decision⟩ := strong e i alive
  refine ⟨e, i, budget, alive, early, k, b, ?_, decision⟩
  apply Nat.lt_of_not_ge
  intro h
  simp [early k h] at decision

theorem strong_population_round_bound (safe : Safety P) (strong : StrongTermination P)
    (hn : 2 ≤ n) :
    ∃ (e : Execution n) (i : Fin n), (stopped e.stop).length ≤ n-2 ∧ e.stop i = none ∧
      (∀ t < n-1, event P e t i = none) ∧ ∃ k b, n-1 ≤ k ∧ event P e k i = some b := by
  obtain ⟨e, i, budget, alive, early, k, b, late, he⟩ :=
    strong_round_lower_bound P safe strong (f := n-2) (by omega)
  exact ⟨e, i, budget, alive, fun t ht => early t (by omega), k, b, by omega, he⟩

def allYes (n : Nat) : Execution n := .initial fun _ => true

/-- Read occupied ports directly from the §6.7 run. Each occurrence has one
sender, one recipient and one transition index. -/
def yesPackets : Traffic n := fun t => ports fun u v => (arrival P (allYes n) t u v).isSome

theorem mem_yesPackets {t u v} :
    (u,v) ∈ yesPackets P t ↔ (arrival P (allYes n) t u v).isSome = true := by
  rw [yesPackets, mem_ports]
  by_cases eq : u = v
  · subst v
    simp [arrival, StoppingRounds.slot, emitted]
  · simp [eq]

/-- Flip exactly the source vote. Stop each reached process on the transition
out of its first reached boundary through the given horizon. No crash-round
packet is released. Processes never reached by the horizon survive forever. -/
def alternate (s : Fin n) (horizon : Nat) : Execution n where
  input q := if q = s then false else true
  stop q := (List.range (horizon+1)).find? fun k => reaches (yesPackets P) k s q
  fragment _ _ _ := false

theorem stopped_by_iff {s q : Fin n} {t horizon : Nat} (ht : t ≤ horizon) :
    (∃ k ≤ t, (alternate P s horizon).stop q = some k) ↔ reaches (yesPackets P) t s q := by
  constructor
  · rintro ⟨k, hk, first⟩
    exact reaches_later hk (List.find?_some (p := fun j => reaches (yesPackets P) j s q) first)
  · intro reached
    cases h : (alternate P s horizon).stop q with
    | none =>
      have absent := List.find?_eq_none.mp h t (List.mem_range.mpr (by omega))
      exact False.elim (absent reached)
    | some k =>
      obtain ⟨_, j, _, eq, earlier⟩ := List.find?_eq_some_iff_getElem.mp h
      simp only [List.getElem_range] at eq earlier
      subst j
      refine ⟨k, ?_, rfl⟩
      apply Nat.le_of_not_gt
      intro lt
      simpa [reached] using earlier t lt

theorem outside_live {s q : Fin n} {t horizon : Nat} (ht : t ≤ horizon)
    (outside : reaches (yesPackets P) t s q = false) :
    live (alternate P s horizon).stop t q = true := by
  cases h : (alternate P s horizon).stop q with
  | none => simp [live, h]
  | some k =>
    have later : ¬ k ≤ t := fun hk => by
      have := (stopped_by_iff P ht).mp ⟨k, hk, h⟩
      simp [outside] at this
    simp [live, h, Nat.le_of_lt (Nat.lt_of_not_ge later)]

/-- A reached sender is silent even on its first affected send. All other
senders have the usual failure-free nonself ports until the next boundary. -/
theorem alternate_emitted {s : Fin n} {t horizon : Nat} (ht : t ≤ horizon) (u v : Fin n) :
    emitted (alternate P s horizon).stop (alternate P s horizon).fragment t u v =
      ((u != v) && !reaches (yesPackets P) t s u) := by
  have iff := stopped_by_iff P (s := s) (q := u) ht
  cases h : (alternate P s horizon).stop u with
  | none =>
    simp [h] at iff
    simp [emitted, h, iff]
  | some k =>
    simp [h] at iff
    by_cases hk : k ≤ t
    · have silent : (alternate P s horizon).fragment t u v = false := rfl
      simp [emitted, h, Nat.not_lt_of_ge hk, iff.mp hk, silent]
    · simp [emitted, h, Nat.lt_of_not_ge hk, Bool.eq_false_iff.mpr (fun r => hk (iff.mpr r))]

/-- Outside the next cone every inbox slot agrees, including empty slots.
A reached sender could not have sent this receiver a packet in the yes run. -/
theorem outside_inbox {s q : Fin n} {t horizon : Nat} (ht : t+1 ≤ horizon)
    (outside : reaches (yesPackets P) (t+1) s q = false)
    (old : ∀ u, reaches (yesPackets P) t s u = false →
      run P (alternate P s horizon) t u = run P (allYes n) t u) (u : Fin n) :
    arrival P (alternate P s horizon) t u q = arrival P (allYes n) t u q := by
  have gate := alternate_emitted P (s := s) (t := t) (horizon := horizon) (by omega) u q
  cases h : reaches (yesPackets P) t s u with
  | false =>
    have clean : emitted (allYes n).stop (allYes n).fragment t u q = (u != q) := by
      simp [allYes, Execution.initial, emitted]
    simp [arrival, StoppingRounds.slot, gate, h, old u h, clean]
  | true =>
    have absent : (arrival P (allYes n) t u q).isSome = false := by
      apply Bool.eq_false_iff.mpr
      intro packet
      have := reaches_succ.mpr (.inr ⟨u, (mem_yesPackets P).mpr packet, h⟩)
      simp [outside] at this
    calc
      _ = none := by simp [arrival, StoppingRounds.slot, gate, h]
      _ = _ := by cases w : arrival P (allYes n) t u q <;> simp_all

theorem outside_state {s q : Fin n} {t horizon : Nat} (ht : t ≤ horizon)
    (outside : reaches (yesPackets P) t s q = false) :
    run P (alternate P s horizon) t q = run P (allYes n) t q := by
  induction t generalizing q with
  | zero =>
    have ne : s ≠ q := by simpa [reaches] using outside
    simp [run, alternate, allYes, Execution.initial, Ne.symm ne]
  | succ t ih =>
    have earlier : reaches (yesPackets P) t s q = false :=
      Bool.eq_false_iff.mpr fun h => by simpa [outside] using reaches_succ.mpr (.inl h)
    have old (u : Fin n) := ih (q := u) (by omega)
    have inbox := funext (outside_inbox P ht outside old)
    simp only [run, outside_live P ht outside, ite_true]
    change StoppingRounds.advance P t q _ (arrival P (alternate P s horizon) t · q) =
      StoppingRounds.advance P t q _ (arrival P (allYes n) t · q)
    rw [old q earlier, inbox]

/-- Exercise 7.20's alternative execution for an observer outside the cone.
It has the same private input, every earlier inbox and the same local states
through the horizon. This observer is a permanent survivor. -/
theorem outside_history {s q : Fin n} {t : Nat} (outside : reaches (yesPackets P) t s q = false) :
    let e := alternate P s t
    e.stop q = none ∧ e.input q = (allYes n).input q ∧
      (∀ k ≤ t, run P e k q = run P (allYes n) k q) ∧
      ∀ k < t, ∀ u, arrival P e k u q = arrival P (allYes n) k u q := by
  have absent (k : Nat) (hk : k ≤ t) : reaches (yesPackets P) k s q = false :=
    Bool.eq_false_iff.mpr fun h => by simpa [outside] using reaches_later hk h
  have initial := absent 0 (Nat.zero_le _)
  have ne : s ≠ q := by simpa [reaches] using initial
  refine ⟨List.find?_eq_none.mpr ?_, by simp [alternate, allYes, Execution.initial, Ne.symm ne],
    fun k hk => outside_state P hk (absent k hk), ?_⟩
  · intro k hk
    simp [absent k (Nat.le_of_lt_succ (List.mem_range.mp hk))]
  · intro k hk
    exact outside_inbox P hk (absent (k+1) hk) (fun _ => outside_state P (Nat.le_of_lt hk))

/-- Lemma 7.26. At the very boundary of any decision in the failure-free
all-yes execution, every input has a temporal path to that decider. -/
theorem lemma_7_26 (safe : Safety P) {q : Fin n} {t b}
    (decision : event P (allYes n) t q = some b) (s : Fin n) :
    reaches (yesPackets P) t s q = true := by
  have yes := safe.cleanYes (allYes n) (fun _ => rfl) (fun _ => rfl) q t b decision
  subst b
  cases h : reaches (yesPackets P) t s q with
  | true => rfl
  | false =>
    obtain ⟨survives, _, states, _⟩ := outside_history P h
    have same : event P (alternate P s t) t q = event P (allYes n) t q := by
      have clean : live (allYes n).stop t q = true := rfl
      simp only [event, clean, states t (Nat.le_refl _), ite_true]
      simp [live, survives]
    have impossible := safe.commitRequiresYes _ q t (same.trans decision) s
    simp [alternate] at impossible

/-- A finite family of individual decision times has a common deadline. -/
theorem common_horizon (weak : WeakTermination P) :
    ∃ t, ∀ q, ∃ k ≤ t, ∃ b, event P (allYes n) k q = some b := by
  have ends := weak (allYes n) (fun _ => rfl)
  let time := fun q => (ends q).choose
  let times := (List.finRange n).map time
  refine ⟨times.foldr max 0, fun q => ⟨time q, ?_, (ends q).choose_spec⟩⟩
  have bound (xs : List Nat) (x : Nat) (mem : x ∈ xs) : x ≤ xs.foldr max 0 := by
    induction xs with
    | nil => simp at mem
    | cons y ys ih =>
      rcases List.mem_cons.mp mem with rfl | tail
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih tail) (Nat.le_max_right _ _)
  exact bound times _ (List.mem_map.mpr ⟨q, List.mem_finRange q, rfl⟩)

/-- The packet bound already holds at *any* common decision deadline,
including the boundary of the last first decision. -/
theorem messages_by_decision (hn : 0 < n) (safe : Safety P) {t : Nat}
    (deadline : ∀ q, ∃ k ≤ t, ∃ b, event P (allYes n) k q = some b) :
    2*n-2 ≤ packetCount (yesPackets P) t := by
  have paths (s q : Fin n) : reaches (yesPackets P) t s q := by
    obtain ⟨k, hk, b, he⟩ := deadline q
    exact reaches_later hk (lemma_7_26 P safe he s)
  have bound := lemma_7_27 (yesPackets P) t (List.finRange n) (List.nodup_finRange _)
    ⟨⟨0, hn⟩, List.mem_finRange _⟩ (fun s _ q => paths s q)
  simpa [Nat.two_mul] using bound

/-- Lynch, Theorem 7.25 (message bound). Even weak termination forces at
least 2n−2 point-to-point packets in a finite failure-free all-yes prefix. -/
theorem theorem_7_25 (hn : 0 < n) (safe : Safety P) (weak : WeakTermination P) :
    ∃ t, (∀ q, ∃ k ≤ t, ∃ b, event P (allYes n) k q = some b) ∧
      2*n-2 ≤ packetCount (yesPackets P) t := by
  obtain ⟨t, deadline⟩ := common_horizon P weak
  exact ⟨t, deadline, messages_by_decision P hn safe deadline⟩

end DistributedAlgorithms.CommitLowerBounds
