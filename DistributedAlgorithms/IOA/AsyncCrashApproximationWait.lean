import DistributedAlgorithms.IOA.AsyncApproxAgreementNetwork

/-! # Asynchronous waits under stopping failures

An actor may stop at any timestamp. A broadcast sent before that cutoff
retains its payload and its per-recipient arrival time. A terminal
broadcast can fill the sender's slot in later rounds. Fairness and the
failure budget are used only to prove progress.
-/

namespace DistributedAlgorithms.IOA.CrashApproximation

open AsyncApproxAgreement
open SharedMemory.ReadWriteWaitFree (Cofinal)

noncomputable section

attribute [local instance] Classical.propDecidable

variable {n f : ℕ}

structure Network (n : ℕ) where
  actor : ℕ → Fin n
  cutoff : Fin n → WithTop ℕ
  arrival : ℕ → Fin n → Fin n → ℕ
  causal : ∀ t p q, t < arrival t p q

namespace Network

variable (N : Network n)

/-- The next actual step, if it exists. Finite prefixes may end mid-wait. -/
def next (p : Fin n) (start : ℕ) : Option ℕ :=
  if h : ∃ t ≥ start, N.actor t = p ∧ (t : WithTop ℕ) < N.cutoff p
  then some (Nat.find h) else none

theorem next_spec {p : Fin n} {s t : ℕ} (h : N.next p s = some t) :
    s ≤ t ∧ N.actor t = p ∧ (t : WithTop ℕ) < N.cutoff p := by
  unfold next at h
  split at h
  · rename_i existsStep
    obtain rfl := Option.some.inj h
    exact Nat.find_spec existsStep
  · contradiction

theorem next_exists {p : Fin n} (live : N.cutoff p = ⊤)
    (fair : Cofinal N.actor p) (s : ℕ) :
    (N.next p s).isSome := by
  obtain ⟨t, ht, ha⟩ := fair s
  have h : ∃ t ≥ s, N.actor t = p ∧ (t : WithTop ℕ) < N.cutoff p :=
    ⟨t, ht, ha, by simp [live]⟩
  simp [next, h]

structure Frame (n : ℕ) where
  time : Fin n → Option ℕ
  value : Fin n → ℝ

def packet (F : Frame n) (q p : Fin n) : Packet :=
  (F.time p).map fun t => (N.arrival t p q, F.value p)

def view (F : Frame n) (q : Fin n) (f : ℕ) : View n (n-f) :=
  waitingSet (N.packet F q) (Nat.sub_le ..)

def Ready (F : Frame n) (q : Fin n) (f : ℕ) : Prop :=
  ∀ j, (N.packet F q ((N.view F q f).sender j)).isSome

theorem ready_of_quorum (F : Frame n) (q : Fin n) (S : Finset (Fin n))
    (quorum : n-f ≤ S.card) (hs : ∀ p ∈ S, (F.time p).isSome) :
    N.Ready F q f := by
  intro j
  refine waitingSet_packet _ quorum ?_ j
  intro p hp
  simpa only [packet, Option.isSome_map] using hs p hp

theorem ready_provenance {F : Frame n} {q : Fin n} (h : N.Ready F q f)
    (j : Fin (n-f)) :
    (F.time ((N.view F q f).sender j)).isSome ∧
      (N.view F q f).value j = F.value ((N.view F q f).sender j) := by
  have hp := h j
  let p := (N.view F q f).sender j
  change (N.packet F q p).isSome at hp
  change (F.time p).isSome ∧ ((N.packet F q p).getD (0, 0)).2 = F.value p
  cases he : F.time p with
  | none => simp [packet, he] at hp
  | some t => simp [packet, he]

def latest (F : Frame n) (q : Fin n) (f : ℕ) : ℕ :=
  Finset.univ.sup fun j : Fin (n-f) =>
    ((N.packet F q ((N.view F q f).sender j)).getD (0, 0)).1

/-- A round completes at a local step strictly after the broadcast and
after each selected packet arrived. The next broadcast may use that step. -/
def close (F : Frame n) (q : Fin n) (f : ℕ) : Option ℕ :=
  if N.Ready F q f then
    (F.time q).bind fun t => N.next q (max t (N.latest F q f) + 1)
  else none

theorem close_ready {F : Frame n} {q : Fin n} {t : ℕ}
    (h : N.close F q f = some t) : N.Ready F q f := by
  unfold close at h
  split at h
  · assumption
  · contradiction

theorem close_progress {F : Frame n} {q : Fin n} (hq : N.cutoff q = ⊤)
    (fair : Cofinal N.actor q) (own : (F.time q).isSome) (ready : N.Ready F q f) :
    (N.close F q f).isSome := by
  cases h : F.time q with
  | none => simp [h] at own
  | some t => simpa [close, ready, h] using N.next_exists hq fair (max t (N.latest F q f) + 1)

theorem close_spec {F : Frame n} {q : Fin n} {t : ℕ} (h : N.close F q f = some t) :
    N.actor t = q ∧ (t : WithTop ℕ) < N.cutoff q ∧
      (∃ s < t, F.time q = some s) ∧
      ∀ j, ∃ a < t, N.packet F q ((N.view F q f).sender j) =
        some (a, (N.view F q f).value j) := by
  have ready := N.close_ready h
  cases he : F.time q with
  | none => simp [close, ready, he] at h
  | some s =>
    have hs := N.next_spec (show N.next q (max s (N.latest F q f) + 1) = some t by
      simpa [close, ready, he] using h)
    refine ⟨hs.2.1, hs.2.2, ⟨s, by omega, rfl⟩, ?_⟩
    intro j
    have hj := ready j
    let p := (N.view F q f).sender j
    change (N.packet F q p).isSome at hj
    have bound := Finset.le_sup (f := fun j : Fin (n-f) =>
      ((N.packet F q ((N.view F q f).sender j)).getD (0, 0)).1) (Finset.mem_univ j)
    change ((N.packet F q p).getD (0, 0)).1 ≤ N.latest F q f at bound
    change ∃ a < t, N.packet F q p = some (a, ((N.packet F q p).getD (0, 0)).2)
    cases hp : N.packet F q p with
    | none => simp [hp] at hj
    | some pair =>
      obtain ⟨a, x⟩ := pair
      simp only [hp, Option.getD_some] at bound
      exact ⟨a, by omega, by simp⟩

end Network
end
end DistributedAlgorithms.IOA.CrashApproximation
