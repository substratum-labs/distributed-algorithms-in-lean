import DistributedAlgorithms.IOA.AsyncApproxAgreementRanks
import DistributedAlgorithms.SharedMemory.ReadWriteWaitFree
import Mathlib.Order.WithBot

/-! # Authenticated asynchronous waits

Messages arriving before the observer starts the round can be buffered.
A waiting set selects the earliest distinct usable sender slots, including
terminal packets which stand in for the sender in subsequent rounds.
-/

namespace DistributedAlgorithms.IOA.AsyncApproxAgreement

open SharedMemory.ReadWriteWaitFree

noncomputable section

variable {n f : ℕ}

/-- A timed ingress history. Correct broadcasts have finite per-recipient delivery
times. A Byzantine slot may be missing or have a different value at each observer.
For a faulty source the ingress projection is the first usable round packet or
terminal substitute. Authentication, suppression of duplicates and filtering
by round or terminal tag are properties of this ingress interface. The
protocol reads at most one entry per name.
Correct actors can still be scheduled after returning, with no protocol work. -/
structure Network (n f : ℕ) where
  bad : Finset (Fin n)
  budget : bad.card ≤ f
  resilience : 5*f < n
  actor : Schedule n
  fair : ∀ p ∉ bad, Cofinal actor p
  delivery : Nat → Fin n → Fin n → Nat
  causal : ∀ t p q, t < delivery t p q
  faulty : Nat → Fin n → Fin n → Option (Nat × ℝ)

abbrev Packet := Option (Nat × ℝ)

/-- Only packets usable for the selected round enter the sorted wait. -/
def stamp : Packet → WithTop Nat
  | none => ⊤
  | some (t, _) => t

/-- Sort usable packets by arrival time, breaking ties by sender order, and
take the first `m` distinct names. Missing slots sort after all arrivals. -/
def waitingSet (packets : Fin n → Packet) {m : ℕ} (bound : m ≤ n) : View n m where
  sender := (Fin.castLEEmb bound).trans (Tuple.sort (stamp ∘ packets)).toEmbedding
  value i := ((packets (Tuple.sort (stamp ∘ packets) (Fin.castLE bound i))).getD (0, 0)).2

/-- A finite quorum of delivered names suffices to exclude all absent entries
from the selected prefix. The sorted view therefore never uses a default. -/
theorem waitingSet_packet {packets : Fin n → Packet} {m : ℕ} (bound : m ≤ n)
    {available : Finset (Fin n)} (quorum : m ≤ available.card)
    (delivered : ∀ q ∈ available, (packets q).isSome) (i : Fin m) :
    (packets ((waitingSet packets bound).sender i)).isSome := by
  let j : Fin n := Fin.castLE bound i
  let order := Tuple.sort (stamp ∘ packets)
  change (packets (order j)).isSome
  by_contra missing
  have hm : packets (order j) = none := by
    cases h : packets (order j) <;> simp_all
  have subset : available ⊆ (Finset.Iio j).map order.toEmbedding := by
    intro p hp
    let k := order.symm p
    have hk : order k = p := Equiv.apply_symm_apply ..
    refine Finset.mem_map.mpr ⟨k, Finset.mem_Iio.mpr ?_, hk⟩
    by_contra! later
    have sorted := Tuple.monotone_sort (stamp ∘ packets) later
    change stamp (packets (order j)) ≤ stamp (packets (order k)) at sorted
    rw [hm, hk] at sorted
    have some := delivered p hp
    cases h : packets p with
    | none => simp [h] at some
    | some a =>
      obtain ⟨t, x⟩ := a
      simp [stamp, h] at sorted
  have card := Finset.card_le_card subset
  simp only [Finset.card_map, Fin.card_Iio] at card
  have hi := i.isLt
  change available.card ≤ i.val at card
  omega

/-- No selected packet follows a sender left outside the waiting set. -/
theorem waitingSet_earliest (packets : Fin n → Packet) {m : ℕ} (bound : m ≤ n)
    (i : Fin m) {p : Fin n} (omitted : p ∉ (waitingSet packets bound).names) :
    stamp (packets ((waitingSet packets bound).sender i)) ≤ stamp (packets p) := by
  let order := Tuple.sort (stamp ∘ packets)
  let k := order.symm p
  have hk : order k = p := Equiv.apply_symm_apply ..
  have position : m ≤ k.val := by
    by_contra! earlier
    apply omitted
    apply Finset.mem_map.mpr
    exact ⟨⟨k.val, earlier⟩, Finset.mem_univ _, hk⟩
  have before : Fin.castLE bound i ≤ k := by
    change i.val ≤ k.val
    have hi := i.isLt
    omega
  have h := Tuple.monotone_sort (stamp ∘ packets) before
  change stamp (packets ((waitingSet packets bound).sender i)) ≤ stamp (packets (order k)) at h
  simpa only [hk] using h

namespace Network

def good (net : Network n f) : Finset (Fin n) := Finset.univ \ net.bad

@[simp] theorem mem_good {net : Network n f} {p : Fin n} :
    p ∈ net.good ↔ p ∉ net.bad := by simp [good]

theorem enough_good (net : Network n f) : n-f ≤ net.good.card := by
  have h := Finset.card_sdiff_add_card_eq_card
    (Finset.subset_univ net.bad)
  change net.good.card + net.bad.card = _ at h
  simp only [Finset.card_univ, Fintype.card_fin] at h
  have := net.budget
  omega

theorem correct_exists (net : Network n f) : ∃ p, p ∉ net.bad := by
  have h := net.enough_good
  have hn := net.resilience
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < net.good.card by omega)
  exact ⟨p, mem_good.mp hp⟩

/-- First actor step at or after the given time. -/
def next (net : Network n f) (q : Fin n) (hq : q ∉ net.bad) (t : ℕ) : ℕ :=
  Nat.find (net.fair q hq t)

theorem next_spec (net : Network n f) (q : Fin n) (hq : q ∉ net.bad) (t : ℕ) :
    t ≤ net.next q hq t ∧ net.actor (net.next q hq t) = q :=
  Nat.find_spec (net.fair q hq t)

theorem next_min (net : Network n f) (q : Fin n) (hq : q ∉ net.bad) {t s : ℕ}
    (hs : t ≤ s) (ha : net.actor s = q) : net.next q hq t ≤ s :=
  Nat.find_min' (net.fair q hq t) ⟨hs, ha⟩

/-- One broadcast per correct actor at the indicated time and value.
A terminated actor retains its terminal broadcast as a substitute. -/
structure Frame (n : ℕ) where
  time : Fin n → ℕ
  value : Fin n → ℝ

def packets (net : Network n f) (r : ℕ) (s : Frame n) (q p : Fin n) : Packet :=
  if p ∈ net.bad then net.faulty r p q
  else some (net.delivery (s.time p) p q, s.value p)

/-- Every correct source contributes its unchanged broadcast value after
that broadcast has actually occurred, even when a terminal packet is reused. -/
theorem packet_of_good (net : Network n f) (r : ℕ) (s : Frame n) (q p : Fin n)
    (hp : p ∉ net.bad) :
    ∃ t > s.time p, net.packets r s q p = some (t, s.value p) :=
  ⟨_, net.causal (s.time p) p q, by simp [packets, hp]⟩

def view (net : Network n f) (r : ℕ) (s : Frame n) (q : Fin n) : View n (n-f) :=
  waitingSet (net.packets r s q) (Nat.sub_le ..)

theorem view_consistent (net : Network n f) (r : ℕ) (s : Frame n) (q : Fin n) :
    (net.view r s q).Consistent net.bad s.value := by
  intro i hi
  change ((net.packets r s q ((net.view r s q).sender i)).getD (0, 0)).2 = _
  simp [packets, hi]

theorem view_packet (net : Network n f) (r : ℕ) (s : Frame n) (q : Fin n) (i : Fin (n-f)) :
    (net.packets r s q ((net.view r s q).sender i)).isSome := by
  apply waitingSet_packet (available := net.good) _ net.enough_good
  intro p hp
  simp [packets, mem_good.mp hp]

/-- All selected packets are buffered by the maximum of their arrival times
and the observer's send. Completion uses the first later step of the observer.
It remains finite without a timing bound or any packet from faulty senders. -/
def close (net : Network n f) (r : ℕ) (s : Frame n) (q : Fin n) (hq : q ∉ net.bad) : ℕ :=
  net.next q hq (max (s.time q) (Finset.univ.sup fun i =>
    ((net.packets r s q ((net.view r s q).sender i)).getD (0, 0)).1) + 1)

theorem close_progress (net : Network n f) (r : ℕ) (s : Frame n) (q : Fin n)
    (hq : q ∉ net.bad) :
    s.time q < net.close r s q hq ∧ net.actor (net.close r s q hq) = q ∧
    ∀ i : Fin (n-f), ∃ t < net.close r s q hq,
      net.packets r s q ((net.view r s q).sender i) = some (t, (net.view r s q).value i) := by
  have h := net.next_spec q hq (max (s.time q) (Finset.univ.sup fun i : Fin (n-f) =>
    ((net.packets r s q ((net.view r s q).sender i)).getD (0, 0)).1) + 1)
  have cut := h.1
  change _ ≤ net.close r s q hq at cut
  refine ⟨?_, h.2, ?_⟩
  · have := le_max_left (s.time q) (Finset.univ.sup fun i : Fin (n-f) =>
      ((net.packets r s q ((net.view r s q).sender i)).getD (0, 0)).1)
    omega
  · intro i
    have packet := net.view_packet r s q i
    have upper := Finset.le_sup (f := fun i : Fin (n-f) =>
      ((net.packets r s q ((net.view r s q).sender i)).getD (0, 0)).1) (Finset.mem_univ i)
    have high := le_max_right (s.time q) (Finset.univ.sup fun i : Fin (n-f) =>
      ((net.packets r s q ((net.view r s q).sender i)).getD (0, 0)).1)
    cases he : net.packets r s q ((net.view r s q).sender i) with
    | none => simp [he] at packet
    | some tv =>
      obtain ⟨t, v⟩ := tv
      have val : (net.view r s q).value i = v := by
        change ((net.packets r s q ((net.view r s q).sender i)).getD (0, 0)).2 = _
        simp [he]
      simp only [he, Option.getD_some] at upper
      exact ⟨t, by omega, by rw [val]⟩

end Network

end

end DistributedAlgorithms.IOA.AsyncApproxAgreement
