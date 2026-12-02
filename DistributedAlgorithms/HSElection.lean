import DistributedAlgorithms.HSLiveness
import DistributedAlgorithms.LCR

/-! Local phase changes and one-shot announcements under arbitrary simultaneous receipts. -/
namespace DistributedAlgorithms.HS

private def ack (s : Local) : Side → Bool
  | .left => s.leftAck
  | .right => s.rightAck

private theorem receive_phase (own : Nat) (s : Local) (p : Packet) :
    (receive own s p).1.phase = s.phase := by
  cases p with
  | out => simp only [receive]; repeat' (first | rfl | split)
  | reply _ _ side => cases side <;> simp only [receive] <;> repeat' (first | rfl | split)

private theorem receive_ack (own : Nat) (s : Local) (p : Packet) (d : Side)
    (h : ack s d = true ∨ p = .reply own s.phase d) :
    ack (receive own s p).1 d = true := by
  rcases h with h | rfl
  · cases p with
    | out => cases d <;> simp_all [receive, ack] <;> repeat' (first | split | assumption | rfl)
    | reply _ _ side => cases d <;> cases side <;> simp_all [receive, ack] <;> repeat' (first | split | assumption | rfl)
  · cases d <;> simp [receive, ack]

private theorem batch_phase (own : Nat) (s : Local) (ps : List Packet) :
    (receiveAll own s ps).1.phase = s.phase := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih => exact (ih _).trans (receive_phase own s p)

private theorem batch_ack (own : Nat) (s : Local) (ps : List Packet) (d : Side)
    (h : ack s d = true ∨ Packet.reply own s.phase d ∈ ps) :
    ack (receiveAll own s ps).1 d = true := by
  induction ps generalizing s with
  | nil => simpa [receiveAll] using h
  | cons p ps ih =>
    change ack (receiveAll own (receive own s p).1 ps).1 d = true
    apply ih (receive own s p).1
    simp only [List.mem_cons] at h
    rcases h with h | h | h
    · exact Or.inl (receive_ack _ _ _ _ (.inl h))
    · exact Or.inl (receive_ack _ _ _ _ (.inr h.symm))
    · exact Or.inr (by simpa only [receive_phase] using h)

private theorem receive_election (own : Nat) (s : Local) (p : Packet) :
    ((receive own s p).1.elected = true ↔ s.elected = true ∨
      ∃ k d r, p = .out own k d r) ∧
    ((receive own s p).1.announced = true ↔ s.announced = true ∨
      (s.elected = false ∧ ∃ k d r, p = .out own k d r)) := by
  cases p with
  | out id k d r =>
    by_cases he : id = own
    · subst id; cases hs : s.elected <;> simp [receive, hs]
    · simp [receive, he] <;> split <;> simp_all <;> split <;> simp_all
  | reply id k d =>
    cases d <;> simp [receive] <;> repeat' (first | split | constructor <;> rfl | rfl)

private theorem batch_election (own : Nat) (s : Local) (ps : List Packet) (e : Bool)
    (h : s.elected = true ↔ e = true ∨ s.announced = true) :
    (receiveAll own s ps).1.elected = true ↔ e = true ∨ (receiveAll own s ps).1.announced = true := by
  induction ps generalizing s with
  | nil => exact h
  | cons p ps ih =>
    apply ih (receive own s p).1
    rw [(receive_election own s p).1, (receive_election own s p).2]
    cases h₁ : s.elected <;> cases h₂ : s.announced <;> cases h₃ : e <;> simp_all

private theorem batch_elected_of_out (own : Nat) (s : Local) (ps : List Packet) (k r : Nat) (d : Side)
    (h : s.elected = true ∨ Packet.out own k d r ∈ ps) : (receiveAll own s ps).1.elected = true := by
  induction ps generalizing s with
  | nil => simpa [receiveAll] using h
  | cons p ps ih =>
    apply ih (receive own s p).1
    simp only [List.mem_cons] at h
    rcases h with h | h | h
    · exact .inl ((receive_election _ _ _).1.mpr (.inl h))
    · exact .inl ((receive_election _ _ _).1.mpr (.inr ⟨_, _, _, h.symm⟩))
    · exact .inr h

private theorem finish_flags (own : Nat) (s : Local) :
    (finish own s).1.elected = s.elected ∧ (finish own s).1.announced = s.announced := by
  simp only [finish]; split <;> exact ⟨rfl, rfl⟩

/-- A persistent election in the execution has a witnessing announcement round. -/
theorem announced_by_of_elected {n : Nat} [NeZero n] (ids : Fin n → Nat) (m : Fin n) (t : Nat)
    (h : ((execute ids t).nodes m).elected = true) :
    ∃ u ≤ t, ((execute ids u).nodes m).announced = true := by
  induction t with
  | zero => contradiction
  | succ t ih =>
    let c := execute ids t
    let old := c.nodes m
    let ps := inbox c.flight m
    let s := { old with announced := false }
    let v := (receiveAll (ids m) s ps).1
    change (finish (ids m) v).1.elected = true at h
    rw [(finish_flags _ _).1] at h
    have hr := batch_election (ids m) s ps old.elected (by simp [s])
    rcases hr.mp h with prev | now
    · obtain ⟨u, hu, ha⟩ := ih prev
      exact ⟨u, by omega, ha⟩
    · exact ⟨t+1, Nat.le_refl _, (finish_flags (ids m) v).2.trans now⟩

private theorem batch_after_election (own : Nat) (s : Local) (ps : List Packet)
    (he : s.elected = true) (ha : s.announced = false) :
    (receiveAll own s ps).1.elected = true ∧ (receiveAll own s ps).1.announced = false := by
  induction ps generalizing s with
  | nil => exact ⟨he, ha⟩
  | cons p ps ih =>
    apply ih (receive own s p).1 ((receive_election _ _ _).1.mpr (.inl he))
    apply Bool.eq_false_iff.mpr
    intro announced
    have h := (receive_election own s p).2.mp announced
    simp [ha, he] at h

/-- A node that has announced stays elected and cannot announce in a later round. -/
theorem no_later_announcement {n : Nat} [NeZero n] (ids : Fin n → Nat) (i : Fin n)
    (t u : Nat) (ha : ((execute ids t).nodes i).announced = true) (hu : t < u) :
    ((execute ids u).nodes i).announced = false := by
  have elected_of_announcement : ((execute ids t).nodes i).elected = true := by
    cases t with
    | zero => contradiction
    | succ t =>
      let c := execute ids t
      let old := c.nodes i
      let s := { old with announced := false }
      let ps := inbox c.flight i
      let v := (receiveAll (ids i) s ps).1
      change (finish (ids i) v).1.announced = true at ha
      rw [(finish_flags _ _).2] at ha
      change (finish (ids i) v).1.elected = true
      rw [(finish_flags _ _).1]
      exact (batch_election (ids i) s ps old.elected (by simp [s])).mpr (.inr ha)
  have later (v : Nat) (hw : ((execute ids v).nodes i).elected = true) :
      ((execute ids (v+1)).nodes i).elected = true ∧ ((execute ids (v+1)).nodes i).announced = false := by
    let c := execute ids v
    let s := { c.nodes i with announced := false }
    let ps := inbox c.flight i
    let b := (receiveAll (ids i) s ps).1
    have ⟨he, hf⟩ := batch_after_election (ids i) s ps hw rfl
    exact ⟨(finish_flags (ids i) b).1.trans he, (finish_flags (ids i) b).2.trans hf⟩
  suffices h : ((execute ids u).nodes i).elected = true ∧ ((execute ids u).nodes i).announced = false from h.2
  induction hu with
  | refl => exact later t elected_of_announcement
  | step _ ih => exact later _ ih.1

/-- Returning own-ID outbound traffic witnesses an actual announcement by the processing round. -/
theorem announced_by_of_own_out {n : Nat} [NeZero n] (ids : Fin n → Nat) (m : Fin n)
    (t k r : Nat) (d : Side)
    (h : Transit.mk m (.out (ids m) k d r) ∈ (execute ids t).flight) :
    ∃ u ≤ t+1, ((execute ids u).nodes m).announced = true := by
  apply announced_by_of_elected
  let c := execute ids t
  let s := { c.nodes m with announced := false }
  let v := (receiveAll (ids m) s (inbox c.flight m)).1
  change (finish (ids m) v).1.elected = true
  rw [(finish_flags _ _).1]
  exact batch_elected_of_out _ s _ k r d (.inr (inbox_contains _ _ _ h))

/-- Actual launch of both oriented probes for the indicated phase. -/
def launched {n : Nat} [NeZero n] (ids : Fin n → Nat) (m : Fin n) (t k : Nat) : Prop :=
  ((execute ids t).nodes m).phase = k ∧ ∀ d,
    Transit.mk (route m d) (.out (ids m) k d (2^k-1)) ∈ (execute ids t).flight

private theorem mem_probes (id k : Nat) (d : Side) :
    (d, Packet.out id k d (2^k-1)) ∈ probes id k := by cases d <;> simp [probes]

theorem launched_initial {n : Nat} [NeZero n] (ids : Fin n → Nat) (m : Fin n) :
    launched ids m 0 0 := by
  refine ⟨rfl, fun d => ?_⟩
  simp only [execute, start, List.mem_flatMap, List.mem_finRange, true_and, send, List.mem_map]
  exact ⟨m, _, mem_probes _ _ d, rfl⟩

/-- Each real local phase either stays fixed or increases by one and sends both probes. -/
theorem step_phase_cases {n : Nat} [NeZero n] (ids : Fin n → Nat) (m : Fin n) (t : Nat) :
    ((execute ids (t+1)).nodes m).phase = ((execute ids t).nodes m).phase ∨
    launched ids m (t+1) (((execute ids t).nodes m).phase+1) := by
  let c := execute ids t
  let old := c.nodes m
  let ps := inbox c.flight m
  let s := { old with announced := false }
  let v := (receiveAll (ids m) s ps).1
  have phase : v.phase = old.phase := batch_phase _ s ps
  by_cases go : (v.leftAck && v.rightAck && !v.elected) = true
  · right
    constructor
    · change (finish (ids m) v).1.phase = old.phase+1
      simp [finish, go, phase]
    · intro d
      apply step_contains_send ids c m
      change _ ∈ (receiveAll (ids m) s ps).2 ++ (finish (ids m) v).2
      apply List.mem_append_right
      simpa [finish, go, phase] using mem_probes (ids m) (old.phase+1) d
  · left
    change (finish (ids m) v).1.phase = old.phase
    simpa [finish, go] using phase

/-- Reaching phase k implies an actual launch of its two packets at some time. -/
theorem launched_by_of_phase_le {n : Nat} [NeZero n] (ids : Fin n → Nat) (m : Fin n) (t k : Nat)
    (h : k ≤ ((execute ids t).nodes m).phase) : ∃ u ≤ t, launched ids m u k := by
  induction t with
  | zero =>
    change k ≤ 0 at h
    obtain rfl : k = 0 := by omega
    exact ⟨0, Nat.le_refl _, launched_initial _ _⟩
  | succ t ih =>
    by_cases already : k ≤ ((execute ids t).nodes m).phase
    · obtain ⟨u, h₁, h₂⟩ := ih already
      exact ⟨u, by omega, h₂⟩
    · rcases step_phase_cases ids m t with same | advanced
      · omega
      · have he := advanced.1
        obtain rfl : k = ((execute ids t).nodes m).phase+1 := by omega
        exact ⟨_, Nat.le_refl _, advanced⟩

private theorem phase_mono {n : Nat} [NeZero n] (ids : Fin n → Nat) (m : Fin n) (t u : Nat)
    (h : t ≤ u) : ((execute ids t).nodes m).phase ≤ ((execute ids u).nodes m).phase := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rename_i v _
    change _ ≤ ((execute ids (v+1)).nodes m).phase
    rcases step_phase_cases ids m v with same | advanced
    · omega
    · have he := advanced.1
      omega

/-- Two actual matching replies force a phase change unless the owner is already elected
or elects itself while processing other traffic in the same round. -/
theorem progress_of_two_replies {n : Nat} [NeZero n] (ids : Fin n → Nat) (m : Fin n)
    (t k : Nat) (hk : k ≤ ((execute ids t).nodes m).phase)
    (replies : ∀ d, Transit.mk m (.reply (ids m) k d) ∈ (execute ids t).flight) :
    (∃ u ≤ t+1, ((execute ids u).nodes m).announced = true) ∨
    (∃ u ≤ t+1, launched ids m u (k+1)) := by
  let c := execute ids t
  let old := c.nodes m
  let ps := inbox c.flight m
  let s := { old with announced := false }
  let v := (receiveAll (ids m) s ps).1
  by_cases passed : k+1 ≤ old.phase
  · obtain ⟨u, hu, h⟩ := launched_by_of_phase_le ids m t (k+1) passed
    exact .inr ⟨u, by omega, h⟩
  have heq : old.phase = k := by change k ≤ old.phase at hk; omega
  by_cases won : v.elected = true
  · left
    apply announced_by_of_elected
    change (finish (ids m) v).1.elected = true
    exact (finish_flags _ _).1.trans won
  have bits (d : Side) : ack v d = true := by
    apply batch_ack (ids m) s ps d
    right
    change Packet.reply (ids m) old.phase d ∈ ps
    rw [heq]
    exact inbox_contains _ _ _ (replies d)
  have leftBit : v.leftAck = true := bits .left
  have rightBit : v.rightAck = true := bits .right
  have go : (v.leftAck && v.rightAck && !v.elected) = true := by simp [leftBit, rightBit, Bool.eq_false_iff.mpr won]
  have phase : v.phase = k := (batch_phase _ s ps).trans heq
  have hnew : ((execute ids (t+1)).nodes m).phase = k+1 := by
    change (finish (ids m) v).1.phase = k+1
    simp [finish, go, phase]
  exact .inr (launched_by_of_phase_le ids m (t+1) (k+1) (by omega))

/-- In a finite reliable ring a maximum eventually announces in the actual execution. -/
theorem maximum_elected_eventually {n : Nat} [NeZero n] (ids : Fin n → Nat)
    (inj : Function.Injective ids) (m : Fin n) (maximum : ∀ i, ids i ≤ ids m) :
    ∃ t, ((execute ids t).nodes m).announced = true := by
  let win := ∃ t, ((execute ids t).nodes m).announced = true
  have long (t k : Nat) (launch : launched ids m t k) (cover : n ≤ 2^k) : win := by
    have hp := maximum_out_right_returns ids inj m maximum t k (2^k-1) (by omega) (launch.2 .right)
    obtain ⟨u, _, ha⟩ := announced_by_of_own_out ids m _ _ _ _ hp
    exact ⟨u, ha⟩
  have reach (k : Nat) : win ∨ ∃ t, launched ids m t k := by
    induction k with
    | zero => exact .inr ⟨0, launched_initial _ _⟩
    | succ k ih =>
      rcases ih with ha | ⟨t, launch⟩
      · exact .inl ha
      by_cases short : 2^k < n
      · obtain ⟨hl, hr⟩ := maximum_short_phase_replies ids inj m maximum t k short
          (launch.2 .left) (launch.2 .right)
        let u := t + 2 * (2^k) - 1
        have hpow : 0 < 2^k := Nat.pow_pos (by decide)
        have htime : t ≤ u := by dsimp [u]; omega
        have hk := phase_mono ids m t u htime
        rw [launch.1] at hk
        rcases progress_of_two_replies ids m u k hk (fun d => by cases d <;> assumption) with
          ⟨v, _, ha⟩ | ⟨v, _, next⟩
        · exact .inl ⟨v, ha⟩
        · exact .inr ⟨v, next⟩
      · exact .inl (long t k launch (by omega))
  rcases reach n with ha | ⟨t, launch⟩
  · exact ha
  · exact long t n launch (Nat.le_of_lt (Nat.lt_two_pow_self))

/-- Some node announces, it has maximum ID, and every announcer in every round is that node. -/
theorem elects_unique_maximum {n : Nat} [NeZero n] (ids : Fin n → Nat) (inj : Function.Injective ids) :
    ∃ m, (∀ i, ids i ≤ ids m) ∧ (∃ t, ((execute ids t).nodes m).announced = true) ∧
      ∀ t i, ((execute ids t).nodes i).announced = true → i = m := by
  obtain ⟨m, maximum⟩ := LCR.maximum_exists ids
  refine ⟨m, maximum, maximum_elected_eventually ids inj m maximum, ?_⟩
  intro t i ha
  exact inj (Nat.le_antisymm (maximum i) (announcement_only_maximum ids inj t i ha m))

end DistributedAlgorithms.HS
