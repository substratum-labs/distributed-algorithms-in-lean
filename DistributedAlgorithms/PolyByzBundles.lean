import DistributedAlgorithms.PolyByz
import DistributedAlgorithms.ConsistentTraffic

namespace DistributedAlgorithms.PolyByzBundles
open DistributedAlgorithms.ConsistentBroadcast DistributedAlgorithms.PolyByz
variable {n : Nat}

/-- The finite family of protocol instances, through stage `f`. -/
def instances (n f : Nat) : List (Nat × Fin n) :=
  (List.range (f+1)).flatMap fun i => (List.finRange n).map fun p => (i,p)

def tagOf (a : Nat × Fin n) : Tag n Unit := ⟨a.2, 2*a.1+1, ()⟩

theorem mem_instances (f : Nat) (a : Nat × Fin n) :
    a ∈ instances n f ↔ a.1 < f+1 := by
  rcases a with ⟨i,p⟩
  simp [instances]

theorem tag_injective : Function.Injective (tagOf (n := n)) := by
  intro ⟨i,p⟩ ⟨j,q⟩ h
  have hp : p = q := congrArg Tag.origin h
  have hi : 2*i+1 = 2*j+1 := congrArg Tag.round h
  congr 1 <;> omega

/-- Reports actually sent at the explicit absolute send clock.  Self copies are
    retained here; only the counting function excludes them. -/
def reports (w : Network n) (f r : Nat) (p _q : Fin n) : List (Packet n Unit) :=
  (instances n f).flatMap fun a =>
    let e := instanceFor w (a.1, fired w f a.1) a.2
    (if r = e.tag.round ∧ p = a.2 ∧ w.good p = true ∧ e.initiated = true
      then [.init e.tag] else []) ++
    (if e.tag.round < r ∧ r ≤ 2*(f+1) ∧ w.good p = true ∧
        emit e f (r-e.tag.round-1) (run e f (r-e.tag.round-1)) p = true
      then [.echo e.tag] else [])

/-- A faulty sender's packet list is passed through unchanged. -/
def port (w : Network n) (f r : Nat) (p q : Fin n) : List (Packet n Unit) :=
  if w.good p then reports w f r p q else w.faulty r p q

/-- No two origin/stage pairs share a tag. -/
@[simp] theorem tagOf_eq_iff (a b : Nat × Fin n) : tagOf a = tagOf b ↔ a = b :=
  tag_injective.eq_iff

private theorem mem_cond_singleton {α : Type} (x y : α) (P : Prop) [Decidable P] :
    x ∈ (if P then [y] else []) ↔ P ∧ x = y := by
  by_cases h : P <;> simp [h]

/-- Exact INIT membership, with no other instance able to supply this tag. -/
theorem init_mem_reports (w : Network n) (f r : Nat) (a : Nat × Fin n) (p q : Fin n) :
    Packet.init (tagOf a) ∈ reports w f r p q ↔
      a ∈ instances n f ∧ r = (tagOf a).round ∧ p = a.2 ∧
        w.good p = true ∧ fired w f a.1 a.2 = true := by
  unfold reports
  simp only [List.mem_flatMap, List.mem_append, mem_cond_singleton]
  change (∃ b ∈ instances n f,
    ((r = (tagOf b).round ∧ p = b.2 ∧ w.good p = true ∧ fired w f b.1 b.2 = true) ∧
        Packet.init (tagOf a) = Packet.init (tagOf b)) ∨
    (((tagOf b).round < r ∧ r ≤ 2*(f+1) ∧ w.good p = true ∧
        emit (instanceFor w (b.1, fired w f b.1) b.2) f (r-(tagOf b).round-1)
          (run (instanceFor w (b.1, fired w f b.1) b.2) f (r-(tagOf b).round-1)) p = true) ∧
        Packet.init (tagOf a) = Packet.echo (tagOf b))) ↔ _
  simp only [Packet.init.injEq, tagOf_eq_iff, reduceCtorEq, and_false, or_false]
  constructor
  · rintro ⟨b, hb, h, eq⟩
    subst b
    exact ⟨hb, h⟩
  · intro h
    exact ⟨a, h.1, h.2, rfl⟩

/-- Exact ECHO membership; all active tags share one physical envelope. -/
theorem echo_mem_reports (w : Network n) (f r : Nat) (a : Nat × Fin n) (p q : Fin n) :
    Packet.echo (tagOf a) ∈ reports w f r p q ↔
      a ∈ instances n f ∧ (tagOf a).round < r ∧ r ≤ 2*(f+1) ∧ w.good p = true ∧
        emit (instanceFor w (a.1, fired w f a.1) a.2) f (r-(tagOf a).round-1)
          (run (instanceFor w (a.1, fired w f a.1) a.2) f (r-(tagOf a).round-1)) p = true := by
  unfold reports
  simp only [List.mem_flatMap, List.mem_append, mem_cond_singleton]
  change (∃ b ∈ instances n f,
    ((r = (tagOf b).round ∧ p = b.2 ∧ w.good p = true ∧ fired w f b.1 b.2 = true) ∧
        Packet.echo (tagOf a) = Packet.init (tagOf b)) ∨
    (((tagOf b).round < r ∧ r ≤ 2*(f+1) ∧ w.good p = true ∧
        emit (instanceFor w (b.1, fired w f b.1) b.2) f (r-(tagOf b).round-1)
          (run (instanceFor w (b.1, fired w f b.1) b.2) f (r-(tagOf b).round-1)) p = true) ∧
        Packet.echo (tagOf a) = Packet.echo (tagOf b))) ↔ _
  simp only [Packet.echo.injEq, tagOf_eq_iff, reduceCtorEq, and_false, false_or]
  constructor
  · rintro ⟨b, hb, h, eq⟩
    subst b
    exact ⟨hb, h⟩
  · intro h
    exact ⟨a, h.1, h.2, rfl⟩

/-- A faulty port is preserved as a list, including invalid tags and duplicates. -/
theorem faulty_port (w : Network n) (f r : Nat) (p q : Fin n) (bad : w.good p = false) :
    port w f r p q = w.faulty r p q := by
  simp [port, bad]

/-- Projection at every physical INIT sender port. An honest non-origin
    contributes no INIT for this tag; an arbitrary faulty sender's list is
    preserved. The protocol reads only the designated origin via `gotInit`. -/
theorem init_sender_projection (w : Network n) (f i : Nat) (o p q : Fin n)
    (hi : i < f+1) :
    project (.init (tagOf (i,o))) (port w f (2*i+1) p q) =
      project (.init (tagOf (i,o)))
        (if w.good p then
          (if p = o ∧ fired w f i o = true then [.init (tagOf (i,o))] else [])
         else w.faulty (2*i+1) p q) := by
  cases good : w.good p with
  | false => simp [port, good]
  | true =>
    simp only [project, port, good, ↓reduceIte, init_mem_reports]
    by_cases isOrigin : p = o <;> cases fired w f i o <;>
      simp [mem_instances, hi, tagOf, isOrigin]

/-- INIT is read only at its designated clock and origin port, whether that
    origin is honest or faulty. No honesty assumption is imposed on the receiver. -/
theorem init_projection (w : Network n) (f i : Nat) (o q : Fin n) (hi : i < f+1) :
    project (.init (tagOf (i,o))) (port w f (2*i+1) o q) =
      gotInit (instanceFor w (i,fired w f i) o) q := by
  cases good : w.good o with
  | false => simp [project, port, good, gotInit, instanceFor, tagOf]
  | true =>
    simp only [project, port, good, ↓reduceIte, init_mem_reports]
    cases fire : fired w f i o <;>
      simp [mem_instances, hi, tagOf, gotInit, instanceFor, good, fire]

/-- Every admissible ECHO clock projects to the same per-tag port, for every
    physical sender and receiver, including faulty senders and local self-copy. -/
theorem echo_projection (w : Network n) (f i k : Nat) (o p q : Fin n)
    (hi : i < f+1) (due : 2*i+1+k+1 ≤ 2*(f+1)) :
    project (.echo (tagOf (i,o))) (port w f (2*i+1+k+1) p q) =
      echoPort (instanceFor w (i,fired w f i) o) f k
        (run (instanceFor w (i,fired w f i) o) f k) p q := by
  cases good : w.good p with
  | false => simp [project, port, good, echoPort, instanceFor, tagOf]
  | true =>
    have after : 2*i+1 < 2*i+1+k+1 := by omega
    have offset : 2*i+1+k+1-(2*i+1)-1 = k := by omega
    simp only [project, port, good, ↓reduceIte, echo_mem_reports]
    simp only [tagOf, offset]
    have honest : (instanceFor w (i,fired w f i) o).good p = true := good
    cases fire : emit (instanceFor w (i,fired w f i) o) f k
        (run (instanceFor w (i,fired w f i) o) f k) p <;>
      simp [mem_instances, hi, due, after, echoPort, honest, fire]

/-- Empty lists send no envelope. A nonempty list is one variable-length
    envelope at this sender/receiver/absolute-round port. Local self-copy is
    represented too, and is excluded only by `charged`. -/
def envelope (w : Network n) (f r : Nat) (p q : Fin n) : Option (List (Packet n Unit)) :=
  match port w f r p q with
  | [] => none
  | x :: xs => some (x :: xs)

/-- Decoding a bundle loses no packet, order, or duplicate, even on faulty
    ports. Absence decodes to the original empty list. -/
theorem envelope_lossless (w : Network n) (f r : Nat) (p q : Fin n) :
    (envelope w f r p q).getD [] = port w f r p q := by
  unfold envelope
  cases port w f r p q <;> rfl

/-- Honest multicast includes the same local self-copy as each remote port. -/
theorem honest_self_copy (w : Network n) (f r : Nat) (p q : Fin n)
    (good : w.good p = true) : port w f r p p = port w f r p q := by
  simp [port, good, reports]

/-- The actual nonempty honest NONSELF envelope indicator. -/
def charged (w : Network n) (f r : Nat) (p q : Fin n) : Bool :=
  w.good p && decide (q ≠ p) && (envelope w f r p q).isSome

def roundEnvelopes (w : Network n) (f r : Nat) : Nat :=
  ((List.finRange n).map fun p => count (charged w f r p)).sum

/-- Direct measurement of rounds 1 through `t`, without a capped horizon or a
    complexity bound in the counter. Report multiplicity affects envelope
    length, not the number of envelopes at an occupied physical port. -/
def envelopeCount (w : Network n) (f : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => envelopeCount w f t + roundEnvelopes w f (t+1)

theorem reports_zero (w : Network n) (f : Nat) (p q : Fin n) :
    reports w f 0 p q = [] := by
  simp [reports, instanceFor]

/-- Honest reports cease after the decision deadline. Faulty lists are still
    preserved by `port`, with no bound on their size or time. -/
theorem reports_after (w : Network n) (f r : Nat) (p q : Fin n) (late : 2*(f+1) < r) :
    reports w f r p q = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro packet mem
  obtain ⟨a, ha, h⟩ := List.mem_flatMap.mp mem
  have stage := mem_instances f a |>.mp ha
  have notInit : r ≠ 2*a.1+1 := by omega
  have notEcho : ¬ r ≤ 2*(f+1) := by omega
  simp [instanceFor, notInit, notEcho] at h

@[simp] theorem self_not_charged (w : Network n) (f r : Nat) (p : Fin n) :
    charged w f r p p = false := by
  simp [charged]

@[simp] theorem empty_not_charged (w : Network n) (f r : Nat) (p q : Fin n)
    (empty : port w f r p q = []) : charged w f r p q = false := by
  simp [charged, envelope, empty]

private theorem peer_count (p : Fin n) : count (fun q => decide (q ≠ p)) = n-1 := by
  have one := (List.nodup_finRange n).count_of_mem (List.mem_finRange p)
  rw [List.count_eq_countP] at one
  have parts := List.length_eq_countP_add_countP (fun q => q == p) (l := List.finRange n)
  simp only [List.length_finRange, one, beq_iff_eq] at parts
  unfold count
  exact Nat.eq_sub_of_add_eq (by simpa [Nat.add_comm] using parts.symm)

private theorem sum_bounded {α : Type} (xs : List α) (g : α → Nat) (B : Nat)
    (h : ∀ x ∈ xs, g x ≤ B) : (xs.map g).sum ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

theorem round_bound (w : Network n) (f r : Nat) : roundEnvelopes w f r ≤ n*(n-1) := by
  unfold roundEnvelopes
  apply Nat.le_trans (sum_bounded _ _ (n-1) ?_) (by simp)
  intro p _
  rw [← peer_count p]
  apply count_mono
  intro q h
  simp only [charged, Bool.and_eq_true_iff] at h
  exact h.1.2

theorem round_after (w : Network n) (f r : Nat) (late : 2*(f+1) < r) :
    roundEnvelopes w f r = 0 := by
  have zero (p q : Fin n) : charged w f r p q = false := by
    cases good : w.good p with
    | false => simp [charged, good]
    | true =>
      apply empty_not_charged
      simp [port, good, reports_after w f r p q late]
  have zeroFn (p : Fin n) : charged w f r p = fun _ => false := funext (zero p)
  simp [roundEnvelopes, count, zeroFn, List.map_const', List.sum_replicate_nat]

/-- A bound derived from one possible occupied envelope per ordered nonself
    port in each round, not a definition of the measured counter. -/
theorem envelope_bound_time (w : Network n) (f t : Nat) :
    envelopeCount w f t ≤ t * (n*(n-1)) := by
  induction t with
  | zero => simp [envelopeCount]
  | succ t ih =>
    rw [envelopeCount, Nat.succ_mul]
    exact Nat.add_le_add ih (round_bound w f (t+1))

theorem envelope_stable (w : Network n) (f t : Nat) (late : 2*(f+1) ≤ t) :
    envelopeCount w f t = envelopeCount w f (2*(f+1)) := by
  induction late with
  | refl => rfl
  | @step t ht ih =>
    have le : 2*(f+1) ≤ t := ht
    rw [envelopeCount, round_after w f (t+1) (by omega), Nat.add_zero, ih]

/-- Unconditional honest nonself envelope bound, allowing arbitrary repeated
    faulty tags and arbitrary list sizes. No bit-complexity bound is asserted. -/
theorem envelope_bound (w : Network n) (f t : Nat) :
    envelopeCount w f t ≤ 2*(f+1)*n*(n-1) := by
  by_cases early : t ≤ 2*(f+1)
  · exact Nat.le_trans (envelope_bound_time w f t)
      (by simpa [Nat.mul_assoc] using Nat.mul_le_mul_right (n*(n-1)) early)
  · rw [envelope_stable w f t (by omega)]
    simpa [Nat.mul_assoc] using envelope_bound_time w f (2*(f+1))

/-- The concrete bundling convention yields a cubic envelope count under n>3f,
    including the one-process, zero-fault case. It does not bound report bytes. -/
theorem envelope_cubic (w : Network n) (f t : Nat) (size : 3*f < n) :
    envelopeCount w f t ≤ n^3 := by
  have bound := envelope_bound w f t
  by_cases solo : n = 1
  · simp [solo] at bound ⊢
    omega
  · have rounds : 2*(f+1) ≤ n := by omega
    have cap := Nat.mul_le_mul (Nat.mul_le_mul_right n rounds) (Nat.sub_le n 1)
    exact Nat.le_trans bound (by simpa [Nat.pow_succ, Nat.mul_assoc] using cap)

end DistributedAlgorithms.PolyByzBundles
