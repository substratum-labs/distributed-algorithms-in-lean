import DistributedAlgorithms.MultiplexedTransmission
import DistributedAlgorithms.ByzantineConnectivity

/-! The executable §6.5 macro-round compiler. A node stores its original
state and only its own relay row. Window runs and the induced virtual fault
transcript below are analytical data, never inputs to the local methods. -/
namespace DistributedAlgorithms.NetworkSimulation

open ByzantineLower ByzantineConnectivity
open MultiplexedTransmission (Config Packet initialLocal localSend localNext)

universe u v
variable {n f : Nat} {S : Type u} {M : Type v}

abbrev windowLength (n : Nat) := n - 1

structure LocalState (n f : Nat) (S : Type u) (M : Type v) where
  base : S
  cache : MultiplexedTransmission.LocalState n f M

/-- The physical envelope is optional; an empty list has no reports. This
does not erase a list-valued payload inside an individual report. -/
def wrap (xs : List (Packet M)) : Option (List (Packet M)) :=
  match xs with
  | [] => none
  | _ :: _ => some xs

def unwrap (xs : Option (List (Packet M))) : List (Packet M) := xs.getD []

@[simp] theorem unwrap_wrap (xs : List (Packet M)) : unwrap (wrap xs) = xs := by
  cases xs <;> rfl

/-- Identify physical ports by their sender and discard self and nonedges,
including arbitrary bad traffic there. Only the receiver's actual inbox is read. -/
def physicalPorts (c : Config n f) (q : Fin n)
    (received : Fin n → Option (List (Packet M))) (p : Fin n) : List (Packet M) :=
  if p ≠ q ∧ c.edge p q = true then unwrap (received p) else []

def postHop (c : Config n f) (q : Fin n) (rho : Nat)
    (old : LocalState n f S M) (received : Fin n → Option (List (Packet M))) :
    MultiplexedTransmission.LocalState n f M :=
  localNext c q (rho % windowLength n + 1) old.cache (physicalPorts c q received)

/-- Remote slots use the post-hop cache. Virtual self communication is local
and independent of physical loops or physical self reports. -/
def virtualInbox [DecidableEq M] (P : Protocol n S M) (q : Fin n) (t : Nat)
    (base : S) (after : MultiplexedTransmission.LocalState n f M) (s : Fin n) : Option M :=
  if s = q then P.send q q t base else PathTransmission.decode f (after s q)

def localInit (P : Protocol n S M) (q : Fin n) (bit : Bool) : LocalState n f S M :=
  let base := P.init q bit
  ⟨base, initialLocal q (fun d => P.send q d 0 base)⟩

def localStep [DecidableEq M] (P : Protocol n S M) (c : Config n f)
    (q : Fin n) (rho : Nat) (old : LocalState n f S M)
    (received : Fin n → Option (List (Packet M))) : LocalState n f S M :=
  let after := postHop c q rho old received
  let t := rho / windowLength n
  if rho % windowLength n + 1 = windowLength n then
    let base := P.next q t old.base (virtualInbox P q t old.base after)
    ⟨base, initialLocal q (fun d => P.send q d (t + 1) base)⟩
  else ⟨old.base, after⟩

/-- A genuine arbitrary-state, arbitrary-message protocol. Physical round
zero executes hop one, including n=2. Decisions include boundary zero and
are hidden at every intermediate physical boundary. -/
def compiled [DecidableEq M] (P : Protocol n S M) (c : Config n f) :
    Protocol n (LocalState n f S M) (List (Packet M)) where
  init := localInit P
  send p q rho old := wrap (localSend c p (rho % windowLength n + 1) old.cache q)
  next := localStep P c
  decide p rho old :=
    if rho % windowLength n = 0 then P.decide p (rho / windowLength n) old.base else none

variable [DecidableEq M]

/-- All correspondences use this actual masked protocol recursion. -/
def physicalState (P : Protocol n S M) (c : Config n f)
    (r : Run n (List (Packet M))) (rho : Nat) : Fin n → LocalState n f S M :=
  state (masked c.edge (compiled P c)) r rho

def actualInbox (P : Protocol n S M) (c : Config n f)
    (r : Run n (List (Packet M))) (rho : Nat) (q : Fin n) :
    Fin n → Option (List (Packet M)) :=
  networkInbox c.edge (compiled P c) r rho (physicalState P c r rho) q

theorem physicalState_succ (P : Protocol n S M) (c : Config n f)
    (r : Run n (List (Packet M))) (rho : Nat) (q : Fin n) :
    physicalState P c r (rho + 1) q =
      localStep P c q rho (physicalState P c r rho q) (actualInbox P c r rho q) :=
  masked_state_succ c.edge (compiled P c) r rho q

theorem windowLength_pos (hn : 2 ≤ n) : 0 < windowLength n := by
  unfold windowLength
  omega

theorem clock_div (hn : 2 ≤ n) (t k : Nat) (hk : k < windowLength n) :
    (t * windowLength n + k) / windowLength n = t := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (windowLength_pos hn),
    Nat.div_eq_of_lt hk, Nat.zero_add]

theorem clock_mod (t k : Nat) (hk : k < windowLength n) :
    (t * windowLength n + k) % windowLength n = k := by
  simp [Nat.add_mod, Nat.mod_eq_of_lt hk]

/-- The window bad list is the real physical transcript, in its original
sender/receiver and packet order. Hop zero is explicitly silent and unused. -/
def windowEnvironment (r : Run n (List (Packet M))) (t : Nat) :
    MultiplexedTransmission.Environment n M where
  good := r.good
  faulty hop p q := if hop = 0 then [] else
    unwrap (r.faultyWire (t * windowLength n + (hop - 1)) p q)

def windowInput (P : Protocol n S M) (c : Config n f)
    (r : Run n (List (Packet M))) (t : Nat) (s d : Fin n) : Option M :=
  P.send s d t (physicalState P c r (t * windowLength n) s).base

def windowRun (P : Protocol n S M) (c : Config n f)
    (r : Run n (List (Packet M))) (t k : Nat) : MultiplexedTransmission.State n f M :=
  MultiplexedTransmission.run c (windowEnvironment r t) (windowInput P c r t) k

theorem last_offset (hn : 2 ≤ n) : windowLength n - 1 < windowLength n := by
  have := windowLength_pos hn
  omega

theorem last_hop (hn : 2 ≤ n) : windowLength n - 1 + 1 = windowLength n := by
  have := windowLength_pos hn
  omega

theorem next_boundary (hn : 2 ≤ n) (t : Nat) :
    (t + 1) * windowLength n = (t * windowLength n + (windowLength n - 1)) + 1 := by
  rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc, last_hop hn]

/-- Boundary caches are initialized from that node's newly stored base.
This follows directly from the preceding final transition, without assuming
anything about delivery or about the virtual execution. It includes ghosts. -/
theorem boundary_cache (P : Protocol n S M) (c : Config n f)
    (r : Run n (List (Packet M))) (hn : 2 ≤ n) (t : Nat) (q : Fin n) :
    (physicalState P c r (t * windowLength n) q).cache =
      initialLocal q (fun d => P.send q d t (physicalState P c r (t * windowLength n) q).base) := by
  cases t with
  | zero => simp only [Nat.zero_mul]; rfl
  | succ t =>
    rw [next_boundary hn, physicalState_succ]
    simp only [localStep, clock_mod t _ (last_offset hn), last_hop hn, ite_true,
      clock_div hn t _ (last_offset hn)]

/-- Exact compatibility with the masked topology, for arbitrary raw routes
and faulty lists. Both self ports and bad nonexistent ports are empty. -/
theorem physicalPorts_eq_window (P : Protocol n S M) (c : Config n f)
    (r : Run n (List (Packet M))) (t k : Nat) (hk : k < windowLength n)
    (caches : ∀ p, (physicalState P c r (t * windowLength n + k) p).cache =
      windowRun P c r t k p) (q : Fin n) :
    physicalPorts c q (actualInbox P c r (t * windowLength n + k) q) =
      MultiplexedTransmission.inbox c (windowEnvironment r t) (k + 1)
        (windowRun P c r t k) q := by
  funext p
  by_cases self : p = q
  · subst p
    simp [physicalPorts, MultiplexedTransmission.inbox, MultiplexedTransmission.port]
  · cases edge : c.edge p q <;> cases good : r.good p <;>
      simp [physicalPorts, actualInbox, networkInbox, compiled,
        MultiplexedTransmission.inbox, MultiplexedTransmission.port,
        windowEnvironment, self, edge, good, clock_mod t k hk, caches]

/-- Stored caches at offset k<L are the actual multiplexed run at k; the
base is constant throughout that window. No route or fault premise is needed
for this operational equality, and it holds even for physical ghost states. -/
theorem window_correspondence (P : Protocol n S M) (c : Config n f)
    (r : Run n (List (Packet M))) (hn : 2 ≤ n) (t k : Nat) (hk : k < windowLength n) :
    ∀ q, (physicalState P c r (t * windowLength n + k) q).base =
        (physicalState P c r (t * windowLength n) q).base ∧
      (physicalState P c r (t * windowLength n + k) q).cache = windowRun P c r t k q := by
  induction k with
  | zero =>
    intro q
    constructor
    · rfl
    · exact boundary_cache P c r hn t q
  | succ k ih =>
    have small : k < windowLength n := by omega
    have prev := ih small
    intro q
    have off : k + 1 ≠ windowLength n := by omega
    rw [show t * windowLength n + (k + 1) = (t * windowLength n + k) + 1 by omega,
      physicalState_succ]
    simp only [localStep, clock_mod t k small, off, ite_false]
    constructor
    · exact (prev q).1
    · unfold postHop
      rw [clock_mod t k small]
      rw [(prev q).2, physicalPorts_eq_window P c r t k small (fun p => (prev p).2) q]
      rfl

theorem base_within_window (P : Protocol n S M) (c : Config n f)
    (r : Run n (List (Packet M))) (hn : 2 ≤ n) (t k : Nat)
    (hk : k < windowLength n) (q : Fin n) :
    (physicalState P c r (t * windowLength n + k) q).base =
      (physicalState P c r (t * windowLength n) q).base :=
  (window_correspondence P c r hn t k hk q).1

theorem cache_within_window (P : Protocol n S M) (c : Config n f)
    (r : Run n (List (Packet M))) (hn : 2 ≤ n) (t k : Nat)
    (hk : k < windowLength n) (q : Fin n) :
    (physicalState P c r (t * windowLength n + k) q).cache = windowRun P c r t k q :=
  (window_correspondence P c r hn t k hk q).2

/-- Includes the last hop: this is the updated cache before localStep may
discard it. It is not the stored cache at the next macro boundary. -/
theorem postHop_eq_window (P : Protocol n S M) (c : Config n f)
    (r : Run n (List (Packet M))) (hn : 2 ≤ n) (t k : Nat)
    (hk : k < windowLength n) (q : Fin n) :
    postHop c q (t * windowLength n + k)
        (physicalState P c r (t * windowLength n + k) q)
        (actualInbox P c r (t * windowLength n + k) q) =
      windowRun P c r t (k + 1) q := by
  unfold postHop
  rw [clock_mod t k hk, cache_within_window P c r hn t k hk q,
    physicalPorts_eq_window P c r t k hk (cache_within_window P c r hn t k hk) q]
  rfl

def preReset (P : Protocol n S M) (c : Config n f)
    (r : Run n (List (Packet M))) (t : Nat) (q : Fin n) :
    MultiplexedTransmission.LocalState n f M :=
  let rho := t * windowLength n + (windowLength n - 1)
  postHop c q rho (physicalState P c r rho q) (actualInbox P c r rho q)

theorem preReset_eq_window (P : Protocol n S M) (c : Config n f)
    (r : Run n (List (Packet M))) (hn : 2 ≤ n) (t : Nat) (q : Fin n) :
    preReset P c r t q = windowRun P c r t (windowLength n) q := by
  simpa only [preReset, last_hop hn] using
    postHop_eq_window P c r hn t _ (last_offset hn) q

theorem boundary_base_step (P : Protocol n S M) (c : Config n f)
    (r : Run n (List (Packet M))) (hn : 2 ≤ n) (t : Nat) (q : Fin n) :
    (physicalState P c r ((t + 1) * windowLength n) q).base =
      P.next q t (physicalState P c r (t * windowLength n) q).base
        (virtualInbox P q t (physicalState P c r (t * windowLength n) q).base
          (preReset P c r t q)) := by
  rw [next_boundary hn, physicalState_succ]
  simp only [localStep, clock_mod t _ (last_offset hn), last_hop hn, ite_true,
    clock_div hn t _ (last_offset hn)]
  change P.next q t _ (virtualInbox P q t _ (preReset P c r t q)) = _
  rw [base_within_window P c r hn t _ (last_offset hn) q]

/-- The actual local cache projects to the accepted single-channel execution,
with the same ordered bad-packet projection. -/
theorem cache_channel (P : Protocol n S M) (c : Config n f)
    (r : Run n (List (Packet M))) (hn : 2 ≤ n) (t k : Nat)
    (hk : k < windowLength n) (s d : Fin n) (distinct : s ≠ d) (q : Fin n) :
    (physicalState P c r (t * windowLength n + k) q).cache s d =
      PathTransmission.run (c.channel s d)
        (MultiplexedTransmission.projectEnvironment (windowEnvironment r t) s d)
        (windowInput P c r t s d) k q := by
  rw [cache_within_window P c r hn t k hk q]
  exact congrFun (MultiplexedTransmission.run_project c (windowEnvironment r t)
    (windowInput P c r t) s d distinct k) q

/-- Good-to-good remote delivery, including an absent source message, is
derived from the supplied routes and the physical vertex fault budget. -/
theorem remote_delivery (P : Protocol n S M) (c : Config n f)
    (valid : MultiplexedTransmission.Valid c)
    (disjoint : MultiplexedTransmission.InternallyDisjoint c)
    (r : Run n (List (Packet M))) (hn : 2 ≤ n) (budget : faultCount r ≤ f)
    (t : Nat) (s d : Fin n) (distinct : s ≠ d)
    (hs : r.good s = true) (hd : r.good d = true) :
    PathTransmission.decode f (preReset P c r t d s d) =
      P.send s d t (physicalState P c r (t * windowLength n) s).base := by
  rw [preReset_eq_window P c r hn t d]
  exact MultiplexedTransmission.reliable_transmission c (windowEnvironment r t)
    (windowInput P c r t) s d distinct (valid s d distinct) (disjoint s d distinct)
    hs hd budget (windowLength n) (Nat.le_refl _)

/-- Analytical replay of the fixed, independently defined physical execution.
The transcript is virtual round, sender, receiver; its payload is the actual
destination's pre-reset decode. No executable method depends on this run. -/
def inducedRun (P : Protocol n S M) (c : Config n f)
    (r : Run n (List (Packet M))) : Run n M where
  input := r.input
  good := r.good
  faultyWire t s d := PathTransmission.decode f (preReset P c r t d s d)

@[simp] theorem inducedRun_input (P : Protocol n S M) (c : Config n f)
    (r : Run n (List (Packet M))) : (inducedRun P c r).input = r.input := rfl

@[simp] theorem inducedRun_good (P : Protocol n S M) (c : Config n f)
    (r : Run n (List (Packet M))) : (inducedRun P c r).good = r.good := rfl

@[simp] theorem inducedRun_faultCount (P : Protocol n S M) (c : Config n f)
    (r : Run n (List (Packet M))) : faultCount (inducedRun P c r) = faultCount r := rfl

theorem boundary_inbox (P : Protocol n S M) (c : Config n f)
    (valid : MultiplexedTransmission.Valid c)
    (disjoint : MultiplexedTransmission.InternallyDisjoint c)
    (r : Run n (List (Packet M))) (hn : 2 ≤ n) (budget : faultCount r ≤ f)
    (t : Nat)
    (bases : ∀ p, r.good p = true →
      (physicalState P c r (t * windowLength n) p).base = state P (inducedRun P c r) t p)
    (q : Fin n) (hq : r.good q = true) :
    virtualInbox P q t (physicalState P c r (t * windowLength n) q).base
        (preReset P c r t q) =
      inbox P (inducedRun P c r) t (state P (inducedRun P c r) t) q := by
  funext s
  by_cases self : s = q
  · subst s
    simp only [virtualInbox, ite_true, inbox_self, bases q hq]
  · cases hs : r.good s with
    | true =>
      rw [inbox_good P (inducedRun P c r) t _ q s hs]
      simp only [virtualInbox, self, ite_false]
      rw [remote_delivery P c valid disjoint r hn budget t s q self hs hq, bases s hs]
    | false =>
      rw [inbox_faulty P (inducedRun P c r) t _ q s self hs]
      simp only [virtualInbox, self, ite_false, inducedRun]

/-- Honest base-state simulation at every macro boundary. Only good bases
are identified: physical faulty ghosts may differ from virtual faulty ghosts. -/
theorem base_simulation (P : Protocol n S M) (c : Config n f)
    (valid : MultiplexedTransmission.Valid c)
    (disjoint : MultiplexedTransmission.InternallyDisjoint c)
    (r : Run n (List (Packet M))) (hn : 2 ≤ n) (budget : faultCount r ≤ f)
    (t : Nat) (q : Fin n) (hq : r.good q = true) :
    (physicalState P c r (t * windowLength n) q).base = state P (inducedRun P c r) t q := by
  induction t generalizing q with
  | zero => simp only [Nat.zero_mul]; rfl
  | succ t ih =>
    rw [boundary_base_step P c r hn t q,
      boundary_inbox P c valid disjoint r hn budget t ih q hq,
      ih q hq, state_succ]

theorem boundary_div (hn : 2 ≤ n) (t : Nat) :
    t * windowLength n / windowLength n = t := by
  simpa only [Nat.add_zero] using clock_div hn t 0 (windowLength_pos hn)

/-- Exact observations at multiples, including zero. No persistence or
uniform deadline property is required of the original decide method. -/
theorem observation_boundary (P : Protocol n S M) (c : Config n f)
    (valid : MultiplexedTransmission.Valid c)
    (disjoint : MultiplexedTransmission.InternallyDisjoint c)
    (r : Run n (List (Packet M))) (hn : 2 ≤ n) (budget : faultCount r ≤ f)
    (t : Nat) (q : Fin n) (hq : r.good q = true) :
    observe (masked c.edge (compiled P c)) r (t * windowLength n) q =
      observe P (inducedRun P c r) t q := by
  change (if t * windowLength n % windowLength n = 0 then
    P.decide q (t * windowLength n / windowLength n)
      (physicalState P c r (t * windowLength n) q).base else none) = _
  simp only [Nat.mul_mod_left, ite_true, boundary_div hn t,
    base_simulation P c valid disjoint r hn budget t q hq, observe]

theorem observation_between (P : Protocol n S M) (c : Config n f)
    (r : Run n (List (Packet M))) (rho : Nat) (q : Fin n)
    (off : rho % windowLength n ≠ 0) :
    observe (masked c.edge (compiled P c)) r rho q = none := by
  simp [observe, masked, compiled, off]

/-- At every physical time, the observation is either the quotient's virtual
observation (at a boundary) or absent (between boundaries). -/
theorem observation_correspondence (P : Protocol n S M) (c : Config n f)
    (valid : MultiplexedTransmission.Valid c)
    (disjoint : MultiplexedTransmission.InternallyDisjoint c)
    (r : Run n (List (Packet M))) (hn : 2 ≤ n) (budget : faultCount r ≤ f)
    (rho : Nat) (q : Fin n) (hq : r.good q = true) :
    observe (masked c.edge (compiled P c)) r rho q =
      if rho % windowLength n = 0 then observe P (inducedRun P c r) (rho / windowLength n) q
      else none := by
  by_cases h : rho % windowLength n = 0
  · simp only [h, ite_true]
    have time : rho / windowLength n * windowLength n = rho := by
      have := Nat.mod_add_div rho (windowLength n)
      simpa only [h, Nat.zero_add, Nat.mul_comm] using this
    have boundary := observation_boundary P c valid disjoint r hn budget
      (rho / windowLength n) q hq
    rw [time] at boundary
    exact boundary
  · simp only [h, ite_false]
    exact observation_between P c r rho q h

/-- Replay transfers all three properties, including eventual termination
without a common deadline and agreement across unrelated observation times. -/
theorem correct_transfer (P : Protocol n S M) (c : Config n f)
    (valid : MultiplexedTransmission.Valid c)
    (disjoint : MultiplexedTransmission.InternallyDisjoint c)
    (r : Run n (List (Packet M))) (hn : 2 ≤ n) (budget : faultCount r ≤ f)
    (correct : Correct P (inducedRun P c r)) :
    Correct (masked c.edge (compiled P c)) r := by
  have atBoundary := observation_boundary P c valid disjoint r hn budget
  have any := observation_correspondence P c valid disjoint r hn budget
  have decision (rho : Nat) (q : Fin n) (hq : r.good q = true) (value : Bool)
      (h : observe (masked c.edge (compiled P c)) r rho q = some value) :
      observe P (inducedRun P c r) (rho / windowLength n) q = some value := by
    rw [any rho q hq] at h
    split at h
    · exact h
    · contradiction
  constructor
  · intro q hq
    obtain ⟨t, value, h⟩ := correct.termination q hq
    exact ⟨t * windowLength n, value, (atBoundary t q hq).trans h⟩
  · intro value unanimous q hq rho result h
    exact correct.validity value unanimous q hq _ result (decision rho q hq result h)
  · intro p q hp hq rho sigma a b ha hb
    exact correct.agreement p q hp hq _ _ a b
      (decision rho p hp a ha) (decision sigma q hq b hb)

/-- General correctness transfer from complete networks to the actual masked
topology. Raw routes need only distinct-pair validity and internal disjointness;
neither path injectivity nor a reliable-channel oracle is a premise. -/
theorem solvesOn (P : Protocol n S M) (c : Config n f)
    (valid : MultiplexedTransmission.Valid c)
    (disjoint : MultiplexedTransmission.InternallyDisjoint c)
    (hn : 2 ≤ n) (solves : Solves P f) : SolvesOn c.edge (compiled P c) f := by
  intro r budget
  apply correct_transfer P c valid disjoint r hn budget
  exact solves (inducedRun P c r) (by simpa using budget)

/-- A per-observer virtual decision deadline, without requiring persistence. -/
def DecidesBy (P : Protocol n S M) (r : Run n M) (R : Nat) : Prop :=
  ∀ q, r.good q = true → ∃ t, t ≤ R ∧ ∃ value, observe P r t q = some value

theorem deadline_dilation (P : Protocol n S M) (c : Config n f)
    (valid : MultiplexedTransmission.Valid c)
    (disjoint : MultiplexedTransmission.InternallyDisjoint c)
    (r : Run n (List (Packet M))) (hn : 2 ≤ n) (budget : faultCount r ≤ f)
    (R : Nat) (deadline : DecidesBy P (inducedRun P c r) R) :
    DecidesBy (masked c.edge (compiled P c)) r (R * windowLength n) := by
  intro q hq
  obtain ⟨t, ht, value, hv⟩ := deadline q hq
  refine ⟨t * windowLength n, Nat.mul_le_mul_right _ ht, value, ?_⟩
  rw [observation_boundary P c valid disjoint r hn budget t q hq]
  exact hv

/-- Uniform virtual deadlines transfer to every physical run within budget. -/
theorem deadline_dilation_all (P : Protocol n S M) (c : Config n f)
    (valid : MultiplexedTransmission.Valid c)
    (disjoint : MultiplexedTransmission.InternallyDisjoint c) (hn : 2 ≤ n)
    (R : Nat) (deadline : ∀ r : Run n M, faultCount r ≤ f → DecidesBy P r R) :
    ∀ r : Run n (List (Packet M)), faultCount r ≤ f →
      DecidesBy (masked c.edge (compiled P c)) r (R * windowLength n) := by
  intro r budget
  exact deadline_dilation P c valid disjoint r hn budget R
    (deadline (inducedRun P c r) (by simpa using budget))

end DistributedAlgorithms.NetworkSimulation
