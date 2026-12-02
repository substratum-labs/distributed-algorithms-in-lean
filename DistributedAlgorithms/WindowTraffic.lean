import DistributedAlgorithms.NetworkConsensus

/-! Finite physical traffic for the §6.5 compiler used in Exercise 6.36.
The units are tagged report entries and nonempty directed envelopes. A report's
payload is opaque, even when it is itself an empty list. Counting stops at the
specified physical horizon. EIG decisions can coexist with later sends.




-/
namespace DistributedAlgorithms.WindowTraffic

open ByzantineLower ByzantineConnectivity NetworkSimulation
open MultiplexedTransmission (Config Packet sumFin)

universe u v
variable {n f : Nat} {S : Type u} {M α : Type v}

section Counters

variable (K : Protocol n S (List α)) (r : Run n (List α))

/-- Read the sender's output in its actual pre-transition state. Pass the
masked physical protocol as `K` to enforce its topology. The good mask tests
only the sender, so sends to faulty recipients still count. -/
def goodPort (rho : Nat) (p q : Fin n) : List α :=
  if r.good p = true ∧ p ≠ q then (K.send p q rho (state K r rho p)).getD [] else []

private def roundTotal (weight : List α → Nat) (rho : Nat) : Nat :=
  sumFin fun p => sumFin fun q => weight (goodPort K r rho p q)

/-- Number of report entries sent by good nodes during physical rounds [0,H). -/
def entries : Nat → Nat
  | 0 => 0
  | H + 1 => entries H + roundTotal K r List.length H

/-- Number of nonempty envelopes on the same ports during [0,H). -/
def envelopes : Nat → Nat
  | 0 => 0
  | H + 1 => envelopes H + roundTotal K r (fun xs => (!xs.isEmpty).toNat) H

private theorem sumPorts_le {a b : Fin n → Fin n → Nat} (h : ∀ p q, a p q ≤ b p q) :
    sumFin (fun p => sumFin (a p)) ≤ sumFin (fun p => sumFin (b p)) :=
  List.sum_le_sum fun p _ => List.sum_le_sum fun q _ => h p q

/-- Each counted envelope contains at least one report. -/
theorem envelopes_le_entries (H : Nat) : envelopes K r H ≤ entries K r H := by
  induction H with
  | zero => exact Nat.le_refl 0
  | succ H ih =>
    apply Nat.add_le_add ih
    apply sumPorts_le
    intro p q
    cases goodPort K r H p q <;> simp

/-- There are at most n(n−1) directed nonself envelope slots per round,
independently of the routes, the payloads and the length of any list. -/
theorem envelopes_le_ports (H : Nat) : envelopes K r H ≤ H * (n * (n - 1)) := by
  have slots (p : Fin n) : sumFin (fun q => if q ≠ p then 1 else 0) = n - 1 := by
    rw [sumFin, ← Fin.sum_univ_def, Finset.sum_boole, Finset.filter_ne',
      Finset.card_erase_of_mem (Finset.mem_univ p)]
    simp
  induction H with
  | zero => simp [envelopes]
  | succ H ih =>
    rw [envelopes, Nat.succ_mul]
    apply Nat.add_le_add ih
    calc
      _ ≤ sumFin (fun p : Fin n => sumFin (fun q => if q ≠ p then 1 else 0)) := by
        apply sumPorts_le
        intro p q
        by_cases self : q = p
        · subst q
          simp [goodPort]
        · rw [ite_eq_left self]
          exact Bool.toNat_le _
      _ = n * (n - 1) := by simp only [slots, MultiplexedTransmission.sumFin_const]

end Counters

section Compiler

variable [DecidableEq M] (P : Protocol n S M) (c : Config n f) (r : Run n (List (Packet M)))

/-- The actual masked output on a counted port is precisely the window's
ordered list on that port. A bad sender's own list contributes zero, while its
earlier injections remain available to good relays through their real caches. -/
theorem goodPort_eq_window (hn : 2 ≤ n) (t k : Nat) (hk : k < windowLength n)
    (p q : Fin n) :
    goodPort (masked c.edge (compiled P c)) r (t * windowLength n + k) p q =
      if r.good p then MultiplexedTransmission.port c (windowEnvironment r t)
        (k + 1) (windowRun P c r t k) p q else [] := by
  have ports := congrFun (physicalPorts_eq_window P c r t k hk
    (cache_within_window P c r hn t k hk) q) p
  change _ = if r.good p then MultiplexedTransmission.inbox _ _ _ _ q p else []
  rw [← ports]
  by_cases self : p = q <;> cases good : r.good p <;> cases edge : c.edge p q <;>
    simp [goodPort, physicalPorts, actualInbox, networkInbox, unwrap, masked,
      physicalState, self, good, edge]

private theorem roundEntries_eq_window (hn : 2 ≤ n) (t k : Nat) (hk : k < windowLength n) :
    roundTotal (masked c.edge (compiled P c)) r List.length (t * windowLength n + k) =
      MultiplexedTransmission.roundMessages c (windowEnvironment r t) (k + 1)
        (windowRun P c r t k) := by
  unfold roundTotal MultiplexedTransmission.roundMessages
  refine congrArg sumFin (funext fun p => congrArg sumFin (funext fun q => ?_))
  rw [goodPort_eq_window P c r hn t k hk]
  cases good : r.good p <;> simp [windowEnvironment, good]

/-- Exact prefix decomposition. The last increment uses the state at k=L−1,
so the equality includes k=L even though the transition there resets the cache. -/
theorem entries_window_prefix (hn : 2 ≤ n) (t k : Nat) (hk : k ≤ windowLength n) :
    entries (masked c.edge (compiled P c)) r (t * windowLength n + k) =
      entries (masked c.edge (compiled P c)) r (t * windowLength n) +
        MultiplexedTransmission.messages c (windowEnvironment r t) (windowInput P c r t) k := by
  induction k with
  | zero => simp only [Nat.add_zero, MultiplexedTransmission.messages]
  | succ k ih =>
    have before : k < windowLength n := hk
    rw [← Nat.add_assoc, entries, ih (Nat.le_of_lt before),
      roundEntries_eq_window P c r hn t k before, Nat.add_assoc]
    rfl

/-- The single-window report bound for this compiler's ordered lists. -/
abbrev windowBound (n f : Nat) := n * (n - 1) * (2 * f + 1) * (n - 1)

/-- Actual report entries through R complete windows. Validity is required
only on distinct ordered pairs. -/
theorem entries_complete_windows_le (valid : MultiplexedTransmission.Valid c) (hn : 2 ≤ n)
    (R : Nat) :
    entries (masked c.edge (compiled P c)) r (R * windowLength n) ≤ R * windowBound n f := by
  induction R with
  | zero => simp [entries]
  | succ R ih =>
    rw [Nat.succ_mul R (windowLength n),
      entries_window_prefix P c r hn R _ (Nat.le_refl _), Nat.succ_mul]
    exact Nat.add_le_add ih (MultiplexedTransmission.messages_bound c _ _ valid _)

/-- A positive remainder charges at most one additional window. At k=0
the bound charges exactly T window budgets, including T=0. -/
theorem entries_partial_window_le (valid : MultiplexedTransmission.Valid c) (hn : 2 ≤ n)
    (T k : Nat) (hk : k < windowLength n) :
    entries (masked c.edge (compiled P c)) r (T * windowLength n + k) ≤
      (T + (if 0 < k then 1 else 0)) * windowBound n f := by
  cases k with
  | zero => simpa using entries_complete_windows_le P c r valid hn T
  | succ k =>
    rw [entries_window_prefix P c r hn T _ (Nat.le_of_lt hk), ite_eq_left (Nat.zero_lt_succ _),
      Nat.succ_mul]
    exact Nat.add_le_add (entries_complete_windows_le P c r valid hn T)
      (MultiplexedTransmission.messages_bound c _ _ valid _)

end Compiler

open NetworkConsensus

/-- Report entries of the actual compiled whole-packet EIG through its first
f+1 windows. The traffic bound holds for every physical fault pattern. -/
theorem compiledEIG_entries_le (d : Bool) (c : Config n f) (r : Run n (PhysicalMessage n))
    (valid : MultiplexedTransmission.Valid c) (hn : 2 ≤ n) :
    entries (masked c.edge (compiledEIG d c)) r ((f + 1) * windowLength n) ≤
      (f + 1) * windowBound n f :=
  entries_complete_windows_le (eigProtocol d f) c r valid hn (f + 1)

/-- At the same physical boundary a good observer has its EIG decision under
the delivery hypotheses. The counted horizon ends at this observation. -/
theorem compiledEIG_traffic_and_decision (d : Bool) (c : Config n f)
    (r : Run n (PhysicalMessage n)) (valid : MultiplexedTransmission.Valid c)
    (disjoint : MultiplexedTransmission.InternallyDisjoint c) (hn : 2 ≤ n)
    (budget : faultCount r ≤ f) (q : Fin n) (hq : r.good q = true) :
    let K := masked c.edge (compiledEIG d c)
    let H := (f + 1) * windowLength n
    let v := inducedRun (eigProtocol d f) c r
    entries K r H ≤ (f + 1) * windowBound n f ∧
      observe K r H q = some (ByzantineTree.wholeDecision d f v.input v.good (wholeWire v) q) :=
  ⟨compiledEIG_entries_le d c r valid hn,
    compiledEIG_at_deadline d c valid disjoint r hn budget q hq⟩

end DistributedAlgorithms.WindowTraffic
