import DistributedAlgorithms.ByzantineLower

/-! Theorem 6.27: the population lower bound, using the actual three-block
compiler and a separate two-process replay argument. All protocols retain
unrestricted state/message types and the core's eventual, cross-time semantics. -/
namespace DistributedAlgorithms.ByzantinePopulation

open DistributedAlgorithms.ByzantineLower

universe u v
variable {n f : Nat} {S : Type u} {M : Type v}

/-- Original identity `p` belongs to block `p mod 3`. -/
def block (p : Fin n) : Fin 3 := ⟨p.val % 3, Nat.mod_lt _ (by decide)⟩

/-- Block `b` observes the original identity `b`, not a renamed program. -/
def representative (hn : 3 ≤ n) (b : Fin 3) : Fin n := ⟨b.val, by omega⟩

@[simp] theorem block_representative (hn : 3 ≤ n) (b : Fin 3) :
    block (representative hn b) = b := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt b.isLt

theorem block_nonempty (hn : 3 ≤ n) (b : Fin 3) : ∃ p : Fin n, block p = b :=
  ⟨representative hn b, block_representative hn b⟩

def blockMembers (n : Nat) (b : Fin 3) : List (Fin n) :=
  (List.finRange n).filter (fun p => block p == b)

@[simp] theorem mem_blockMembers (p : Fin n) (b : Fin 3) :
    p ∈ blockMembers n b ↔ block p = b := by simp [blockMembers]

/-- The quotient is below any admissible budget, including slack budgets. -/
def blockIndex (hf : n ≤ 3 * f) (p : Fin n) : Fin f := ⟨p.val / 3, by omega⟩

theorem blockIndex_injective (hf : n ≤ 3 * f) (p q : Fin n)
    (same : block p = block q) (index : blockIndex hf p = blockIndex hf q) : p = q := by
  have hm := congrArg Fin.val same
  have hd := congrArg Fin.val index
  simp only [block, blockIndex] at hm hd
  apply Fin.ext
  omega

theorem block_size (hf : n ≤ 3 * f) (b : Fin 3) : (blockMembers n b).length ≤ f := by
  have unique : (blockMembers n b).Nodup := (List.nodup_finRange n).filter _
  have mapped : ((blockMembers n b).map (blockIndex hf)).Nodup := by
    apply List.pairwise_map.mpr
    apply unique.imp_of_mem
    intro p q hp hq hne heq
    exact hne (blockIndex_injective hf p q
      ((mem_blockMembers p b).mp hp |>.trans ((mem_blockMembers q b).mp hq).symm) heq)
  have bound := mapped.length_le_of_subset
    (l₂ := List.finRange f) (by intro a _; exact List.mem_finRange a)
  simpa using bound

theorem block_count_le (hf : n ≤ 3 * f) (b : Fin 3) :
    (List.finRange n).countP (fun p => block p == b) ≤ f := by
  simpa [List.countP_eq_length_filter, blockMembers] using block_size hf b

/-- A packet carries original sender/receiver coordinates, including omission
at individual ports. The outer `Option` in a reduced inbox can omit a whole packet. -/
abbrev Matrix (n : Nat) (M : Type v) := Fin n → Fin n → Option M

def decode (packet : Option (Matrix n M)) (p q : Fin n) : Option M :=
  match packet with
  | none => none
  | some ports => ports p q

/-- Foreign entries are masked; a good block sends only from its old owned
states. The recipient block gets the actual original recipient-specific ports. -/
def blockPacket (P : Protocol n S M) (b c : Fin 3) (t : Nat) (s : Fin n → S) :
    Matrix n M :=
  fun p q => if block p = b ∧ block q = c then P.send p q t (s p) else none

/-- Intra-block traffic (including self) is computed locally. Cross-block
traffic is read only from the actual received packet at `(sender, receiver)`. -/
def blockInbox (P : Protocol n S M) (b : Fin 3) (t : Nat) (s : Fin n → S)
    (received : Fin 3 → Option (Matrix n M)) (q p : Fin n) : Option M :=
  if block p = b then P.send p q t (s p) else decode (received (block p)) p q

/-- Only owned components affect the block's sends, updates and decision.
Foreign initial values are arbitrary; retaining them on update is convenient. -/
def compile (P : Protocol n S M) (hn : 3 ≤ n) :
    Protocol 3 (Fin n → S) (Matrix n M) where
  init _ bit p := P.init p bit
  send b c t s := some (blockPacket P b c t s)
  next b t s received p :=
    if block p = b then P.next p t (s p) (blockInbox P b t s received p) else s p
  decide b t s := P.decide (representative hn b) t (s (representative hn b))

/-- Lift an arbitrary reduced run. On a faulty peer port, decode the faulty
block's external packet to this receiver's block in this very round. No good
original inbox consults a faulty block's ghost state or its local self slot. -/
def liftRun (r : Run 3 (Matrix n M)) : Run n M where
  input p := r.input (block p)
  good p := r.good (block p)
  faultyWire t p q := decode (r.faultyWire t (block p) (block q)) p q

private theorem three_cases (b : Fin 3) : b = 0 ∨ b = 1 ∨ b = 2 := by omega

/-- With at most one faulty reduced identity, all original faults are in one
block. This also covers the fault-free mask, with any block as the cover. -/
theorem faults_in_one_block (r : Run 3 M) (budget : faultCount r ≤ 1) :
    ∃ b : Fin 3, ∀ a, r.good a = false → a = b := by
  cases h0 : r.good 0 <;> cases h1 : r.good 1 <;> cases h2 : r.good 2 <;>
    simp [faultCount, List.finRange_succ, h0, h1, h2] at budget
  all_goals solve
    | (refine ⟨0, ?_⟩; intro a ha; rcases three_cases a with rfl | rfl | rfl <;> simp_all)
    | (refine ⟨1, ?_⟩; intro a ha; rcases three_cases a with rfl | rfl | rfl <;> simp_all)
    | (refine ⟨2, ?_⟩; intro a ha; rcases three_cases a with rfl | rfl | rfl <;> simp_all)

theorem lift_faultCount (hf : n ≤ 3 * f) (r : Run 3 (Matrix n M))
    (budget : faultCount r ≤ 1) : faultCount (liftRun r) ≤ f := by
  obtain ⟨b, cover⟩ := faults_in_one_block r budget
  apply Nat.le_trans (m := (List.finRange n).countP (fun p => block p == b))
  · apply List.countP_mono_left
    intro p _ hp
    have bad : r.good (block p) = false := by simpa [liftRun] using hp
    simpa using cover (block p) bad
  · exact block_count_le hf b

/-- Equality of actual inboxes, split into self, another owned sender, a good
remote block, and a faulty remote block. The hypothesis compares only owned
good states. No consistency is required of any foreign state component. -/
theorem block_inbox (P : Protocol n S M) (hn : 3 ≤ n)
    (r : Run 3 (Matrix n M)) (t : Nat) (s : Fin n → S) (ss : Fin 3 → Fin n → S)
    (matched : ∀ p, r.good (block p) = true → s p = ss (block p) p)
    (q : Fin n) (hq : r.good (block q) = true) :
    inbox P (liftRun r) t s q =
      blockInbox P (block q) t (ss (block q))
        (inbox (compile P hn) r t ss (block q)) q := by
  funext p
  by_cases self : p = q
  · subst p
    rw [inbox_self]
    simp [blockInbox, matched q hq]
  · by_cases same : block p = block q
    · have hp : r.good (block p) = true := by rw [same]; exact hq
      rw [inbox_good P (liftRun r) t s q p hp]
      simp [blockInbox, same, matched p hp]
    · cases hp : r.good (block p) with
      | true =>
          rw [inbox_good P (liftRun r) t s q p hp]
          simp only [blockInbox, same, ↓reduceIte]
          rw [inbox_good (compile P hn) r t ss (block q) (block p) hp]
          simp [compile, decode, blockPacket, matched p hp]
      | false =>
          rw [inbox_faulty P (liftRun r) t s q p self hp]
          simp only [blockInbox, same, ↓reduceIte]
          rw [inbox_faulty (compile P hn) r t ss (block q) (block p) same hp]
          rfl

/-- Full original good states match their owning reduced components at every
round. This holds for every reduced run, even without a fault-budget bound. -/
theorem block_state (P : Protocol n S M) (hn : 3 ≤ n) (r : Run 3 (Matrix n M)) :
    ∀ t p, r.good (block p) = true →
      state P (liftRun r) t p = state (compile P hn) r t (block p) p := by
  intro t
  induction t with
  | zero => intro p _; rfl
  | succ t ih =>
      intro p hp
      rw [state_succ, state_succ]
      change P.next p t (state P (liftRun r) t p)
          (inbox P (liftRun r) t (state P (liftRun r) t) p) =
        if block p = block p then
          P.next p t (state (compile P hn) r t (block p) p)
            (blockInbox P (block p) t (state (compile P hn) r t (block p))
              (inbox (compile P hn) r t (state (compile P hn) r t) (block p)) p)
        else state (compile P hn) r t (block p) p
      rw [ite_eq_left rfl, ih p hp, block_inbox P hn r t _ _ ih p hp]

theorem block_observe (P : Protocol n S M) (hn : 3 ≤ n) (r : Run 3 (Matrix n M))
    (t : Nat) (b : Fin 3) (hb : r.good b = true) :
    observe P (liftRun r) t (representative hn b) = observe (compile P hn) r t b := by
  have good : r.good (block (representative hn b)) = true := by simpa using hb
  simp only [observe, block_state P hn r t (representative hn b) good,
    block_representative]
  rfl

/-- Correctness transfers through representatives, retaining each observer's
own termination witness and comparing arbitrary, possibly different times. -/
theorem compile_correct (P : Protocol n S M) (hn : 3 ≤ n) (r : Run 3 (Matrix n M))
    (h : Correct P (liftRun r)) : Correct (compile P hn) r where
  termination b hb := by
    have good : (liftRun r).good (representative hn b) = true := by simpa [liftRun] using hb
    obtain ⟨t, value, decision⟩ := h.termination (representative hn b) good
    exact ⟨t, value, (block_observe P hn r t b hb).symm.trans decision⟩
  validity value unanimous b hb t decision observed := by
    apply h.validity value (fun p hp => unanimous (block p) hp) (representative hn b)
      (by simpa [liftRun] using hb) t decision
    exact (block_observe P hn r t b hb).trans observed
  agreement b c hb hc t₁ t₂ v₁ v₂ first second := by
    apply h.agreement (representative hn b) (representative hn c)
      (by simpa [liftRun] using hb) (by simpa [liftRun] using hc) t₁ t₂ v₁ v₂
    · exact (block_observe P hn r t₁ b hb).trans first
    · exact (block_observe P hn r t₂ c hc).trans second

theorem compile_solves (P : Protocol n S M) (hn : 3 ≤ n) (hf : n ≤ 3 * f)
    (h : Solves P f) : Solves (compile P hn) 1 := by
  intro r budget
  exact compile_correct P hn r (h (liftRun r) (lift_faultCount hf r budget))

theorem no_population_protocol_of_three_le (P : Protocol n S M)
    (hn : 3 ≤ n) (hf : n ≤ 3 * f) : ¬ Solves P f := by
  intro h
  exact no_three_process_protocol (compile P hn) (compile_solves P hn hf h)

/-- Actual fault-free two-process run, with inputs `false` and `true`. -/
def twoMixedRun : Run 2 M where
  input p := decide (p = 1)
  good _ := true
  faultyWire _ _ _ := none

@[simp] theorem twoMixed_faultCount : faultCount (twoMixedRun (M := M)) = 0 := rfl

/-- Keep only `observer` honest. The other participant replays its actual
peer sends from the independent fault-free mixed-input run, round by round. -/
def twoReplayRun (P : Protocol 2 S M) (observer : Fin 2) : Run 2 M where
  input := (twoMixedRun (M := M)).input
  good p := p == observer
  faultyWire t p q := P.send p q t (state P twoMixedRun t p)

@[simp] theorem twoReplay_good (P : Protocol 2 S M) (observer p : Fin 2) :
    (twoReplayRun P observer).good p = true ↔ p = observer := by simp [twoReplayRun]

@[simp] theorem twoReplay_faultCount (P : Protocol 2 S M) (observer : Fin 2) :
    faultCount (twoReplayRun P observer) = 1 := by
  have cases₂ : observer = 0 ∨ observer = 1 := by omega
  rcases cases₂ with rfl | rfl <;> rfl

/-- The sole good observer has exactly its mixed-run state at all rounds.
The self slot is computed locally; the peer slot is the actual replay port. -/
theorem two_replay_state (P : Protocol 2 S M) (observer : Fin 2) (t : Nat) :
    state P (twoReplayRun P observer) t observer = state P twoMixedRun t observer := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [state_succ, state_succ, ih]
      congr 1
      funext p
      by_cases self : p = observer
      · subst p
        rw [inbox_self, inbox_self, ih]
      · have bad : (twoReplayRun P observer).good p = false := by
          simp [twoReplayRun, self]
        rw [inbox_faulty P (twoReplayRun P observer) t _ observer p self bad,
          inbox_good P twoMixedRun t _ observer p rfl]
        rfl

theorem two_replay_observe (P : Protocol 2 S M) (observer : Fin 2) (t : Nat) :
    observe P (twoReplayRun P observer) t observer = observe P twoMixedRun t observer := by
  simp only [observe, two_replay_state]

/-- Validity in each singleton-honest run forces this observer's own input;
termination supplies its own finite time, which transfers to the mixed run. -/
theorem two_forced_decision (P : Protocol 2 S M) (h : Solves P 1) (p : Fin 2) :
    ∃ t, observe P twoMixedRun t p = some ((twoMixedRun (M := M)).input p) := by
  have correct := h (twoReplayRun P p) (by simp)
  have good : (twoReplayRun P p).good p = true := by simp
  obtain ⟨t, value, observed⟩ := correct.termination p good
  have forced : value = (twoMixedRun (M := M)).input p := by
    apply correct.validity ((twoMixedRun (M := M)).input p) ?_ p good t value observed
    intro q hq
    have eq : q = p := (twoReplay_good P p q).mp hq
    subst q
    rfl
  exact ⟨t, (two_replay_observe P p t).symm.trans (observed.trans (congrArg some forced))⟩

theorem no_two_process_protocol_one (P : Protocol 2 S M) : ¬ Solves P 1 := by
  intro h
  obtain ⟨t₀, zero⟩ := two_forced_decision P h 0
  obtain ⟨t₁, one⟩ := two_forced_decision P h 1
  have correct := h twoMixedRun (by simp)
  have impossible := correct.agreement 0 1 rfl rfl t₀ t₁ false true zero one
  cases impossible

theorem solves_mono (P : Protocol n S M) {g : Nat} (hg : g ≤ f)
    (h : Solves P f) : Solves P g := by
  intro r budget
  exact h r (Nat.le_trans budget hg)

theorem no_two_process_protocol (P : Protocol 2 S M) (hf : 1 ≤ f) : ¬ Solves P f := by
  intro h
  exact no_two_process_protocol_one P (solves_mono P hf h)

/-- Theorem 6.27 for all populations at least two, including nonmultiples of
three and slack fault budgets. The one-process case is deliberately excluded. -/
theorem no_population_protocol (P : Protocol n S M) (hn : 2 ≤ n)
    (hf : n ≤ 3 * f) : ¬ Solves P f := by
  by_cases two : n = 2
  · subst n
    exact no_two_process_protocol P (by omega)
  · exact no_population_protocol_of_three_le P (by omega) hf

theorem population_necessity (P : Protocol n S M) (hn : 2 ≤ n)
    (h : Solves P f) : 3 * f < n := by
  by_cases bound : n ≤ 3 * f
  · exact False.elim (no_population_protocol P hn bound h)
  · omega

end DistributedAlgorithms.ByzantinePopulation
