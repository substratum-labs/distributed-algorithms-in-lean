import Std

/-! # Counting temporal paths in directed packet traffic

Nancy A. Lynch, *Distributed Algorithms* (1996), §7.3.4, Lemma 7.27,
pp. 190–192. A round transfers information from the preceding boundary.
The proof allows more paths by ordering its packets one at a time.
-/

namespace DistributedAlgorithms.CommitTemporal

variable {n : Nat}

abbrev Packet (n : Nat) := Fin n × Fin n
abbrev Traffic (n : Nat) := Nat → List (Packet n)

/-- Enumerate the occupied nonself ports of one synchronous round. -/
def ports (occupied : Fin n → Fin n → Bool) : List (Packet n) :=
  (List.finRange n).flatMap fun u =>
    ((List.finRange n).filter fun v => u != v && occupied u v).map fun v => (u, v)

theorem mem_ports {occupied : Fin n → Fin n → Bool} {u v} :
    (u,v) ∈ ports occupied ↔ u ≠ v ∧ occupied u v = true := by
  simp [ports, List.mem_flatMap, List.mem_map]

/-- At boundary zero a vote reaches its owner. Waiting or one actual packet
extends a path by one round. Both alternatives read the old boundary. -/
def reaches (traffic : Traffic n) : Nat → Fin n → Fin n → Bool
  | 0, s, q => s == q
  | t+1, s, q => reaches traffic t s q ||
      (traffic t).any fun (u,v) => v == q && reaches traffic t s u

theorem reaches_succ {traffic : Traffic n} {t s q} :
    reaches traffic (t+1) s q = true ↔ reaches traffic t s q = true ∨
      ∃ u, (u,q) ∈ traffic t ∧ reaches traffic t s u = true := by
  simp only [reaches, Bool.or_eq_true, List.any_eq_true, Prod.exists,
    Bool.and_eq_true, beq_iff_eq]
  apply or_congr_right
  constructor
  · rintro ⟨u, v, packet, rfl, old⟩
    exact ⟨u, packet, old⟩
  · rintro ⟨u, packet, old⟩
    exact ⟨u, q, packet, rfl, old⟩

theorem reaches_later {traffic : Traffic n} {s q k t} (hkt : k ≤ t)
    (h : reaches traffic k s q = true) : reaches traffic t s q = true := by
  induction hkt with
  | refl => exact h
  | step _ ih => exact reaches_succ.mpr (.inl ih)

/-- Most recent packets first. Each list entry costs one transmission. -/
def history (traffic : Traffic n) : Nat → List (Packet n)
  | 0 => []
  | t+1 => traffic t ++ history traffic t

def packetCount (traffic : Traffic n) (t : Nat) := (history traffic t).length

/-- Relax synchronous delivery by letting the receiver use the entire earlier
serial history, even within its current round. The list head is the last send. -/
def serial : List (Packet n) → Fin n → Fin n → Prop
  | [], s, q => s = q
  | (u,v) :: past, s, q => serial past s q ∨ q = v ∧ serial past s u

theorem serial_wait (later past : List (Packet n)) {s q} (h : serial past s q) :
    serial (later ++ past) s q := by
  induction later with
  | nil => exact h
  | cons _ _ ih => exact Or.inl ih

theorem serial_send (round past : List (Packet n)) {s u q}
    (packet : (u,q) ∈ round) (old : serial past s u) : serial (round ++ past) s q := by
  induction round with
  | nil => simp at packet
  | cons wire rest ih =>
    rcases List.mem_cons.mp packet with eq | mem
    · subst wire
      exact Or.inr ⟨rfl, serial_wait rest past old⟩
    · exact Or.inl (ih mem)

theorem reaches_serial {traffic : Traffic n} {t s q} (h : reaches traffic t s q) :
    serial (history traffic t) s q := by
  induction t generalizing q with
  | zero => simpa [reaches, history, serial] using h
  | succ t ih =>
    rcases reaches_succ.mp h with wait | ⟨u, wire, old⟩
    · exact serial_wait _ _ (ih wait)
    · exact serial_send _ _ wire (ih old)

/-- An origin other than the observer must already have sent a packet. -/
theorem serial_senders {past : List (Packet n)} {s q} (h : serial past s q) :
    s ∈ q :: past.map Prod.fst := by
  induction past generalizing q with
  | nil => simpa [serial] using h
  | cons wire rest ih =>
    rcases h with wait | ⟨_, send⟩
    · rcases List.mem_cons.mp (ih wait) with eq | mem <;> simp [*]
    · rcases List.mem_cons.mp (ih send) with eq | mem <;> simp [*]

/-- Read the serial history backwards. When several receivers know all
sources, deleting the last packet can lose at most its receiver. At the last
remaining receiver, count distinct senders instead. -/
theorem serial_count (past : List (Packet n)) (sources targets : List (Fin n))
    (hs : sources.Nodup) (ht : targets.Nodup)
    (src : ∃ s, s ∈ sources) (dst : ∃ q, q ∈ targets)
    (full : ∀ s ∈ sources, ∀ q ∈ targets, serial past s q) :
    sources.length + targets.length ≤ past.length + 2 := by
  obtain ⟨s, sm⟩ := src
  induction past generalizing targets with
  | nil =>
    obtain ⟨q, qm⟩ := dst
    have a : sources ⊆ [q] := fun x hx => by simpa [serial] using full x hx q qm
    have b : targets ⊆ [s] := fun x hx => by simpa using (full s sm x hx).symm
    have := hs.length_le_of_subset a
    have := ht.length_le_of_subset b
    simp_all only [List.length_cons, List.length_nil]
    omega
  | cons wire rest ih =>
    by_cases other : ∃ q, q ∈ targets.erase wire.2
    · have earlier : ∀ s ∈ sources, ∀ q ∈ targets.erase wire.2, serial rest s q := by
        intro x hx q hq
        obtain ⟨ne, mem⟩ := ht.mem_erase_iff.mp hq
        exact (full x hx q mem).resolve_right fun h => ne h.1
      have bound := ih _ (ht.erase _) other earlier
      have size := List.length_erase (l := targets) (a := wire.2)
      simp only [List.length_cons]
      split at size <;> omega
    · obtain ⟨q, qm⟩ := dst
      have a : sources ⊆ q :: (wire :: rest).map Prod.fst :=
        fun x hx => serial_senders (full x hx q qm)
      have b : targets ⊆ [wire.2] := by
        intro x hx
        apply Classical.byContradiction
        intro ne
        exact other ⟨x, ht.mem_erase_iff.mpr ⟨by simpa using ne, hx⟩⟩
      have := hs.length_le_of_subset a
      have := ht.length_le_of_subset b
      simp_all only [List.length_cons, List.length_map, List.length_nil]
      omega

/-- Lynch, Lemma 7.27. Every origin in a nonempty set of m distinct sources
reaches every participant by t only if at least n+m−2 packets were sent. -/
theorem lemma_7_27 (traffic : Traffic n) (t : Nat) (sources : List (Fin n))
    (hs : sources.Nodup) (src : ∃ s, s ∈ sources)
    (full : ∀ s ∈ sources, ∀ q, reaches traffic t s q = true) :
    n + sources.length - 2 ≤ packetCount traffic t := by
  obtain ⟨s, sm⟩ := src
  have bound := serial_count (history traffic t) sources (List.finRange n) hs
    (List.nodup_finRange n) ⟨s, sm⟩ ⟨s, List.mem_finRange s⟩
    (fun u hu q _ => reaches_serial (full u hu q))
  simp only [List.length_finRange] at bound
  unfold packetCount
  omega

end DistributedAlgorithms.CommitTemporal
