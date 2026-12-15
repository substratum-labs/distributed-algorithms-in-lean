import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# Eventual Round-Based Locking Agreement (Lemma 25.26)

Standalone formalization of the binary rotating-owner locking agreement algorithm
with an arbitrary finite prefix of round message omissions and crash stops
(Lynch, *Distributed Algorithms* §25.6.3, Lemma 25.26; Dwork–Lynch–Stockmeyer,
*Consensus in the Presence of Partial Synchrony*, 1988).

## Stage and Round Indexing

Stages are 0-indexed (`s : Nat`), corresponding to conventional 1-indexed paper
stage `paperStage s = s + 1`, with rotating owner `owner hn s = (s + 1) mod n`
and distinct positive lock tag `stageTag s = s + 1` (while `0` denotes an absent
lock). Each stage `s` comprises four synchronous global rounds:

- `globalRound s 0 = 4 * s + 0` (paper round `4 * s + 1`, stage round 1):
  approvals sent to `owner hn s` and proposal formation.
- `globalRound s 1 = 4 * s + 1` (paper round `4 * s + 2`, stage round 2):
  proposal broadcast from `owner hn s` and lock installation.
- `globalRound s 2 = 4 * s + 2` (paper round `4 * s + 3`, stage round 3):
  ACKs from round-2 installers to `owner hn s` and decision attempt.
- `globalRound s 3 = 4 * s + 3` (paper round `4 * s + 4`, stage round 4):
  simultaneous all-to-all gossip of post-round-2 locks and clearing on strictly
  larger opposite tags.

## Scope

This module formalizes the round-based algorithm and Lemma 25.26 only; it does
not model the timed distributed-clock refinement or timing impossibility bounds.
Safety (`uniform_agreement`, `unanimous_validity`) is proved directly from the
deterministic transition without stabilization, crash-permanence, or `n > 2 * f`
assumptions. Termination (`termination`, `termination_decided`) uses only
schedule predicates (`CrashPermanent`, `NoCrashesFrom`, `SurvivorBound`,
`EventualDelivery`) together with `2 * f < n`.
-/

namespace DistributedAlgorithms.IOA.EventualRoundLocking

/-- Conventional 1-indexed paper stage corresponding to 0-indexed stage `s`. -/
def paperStage (s : Nat) : Nat :=
  s + 1

/-- Global 0-indexed round number for stage `s` and intra-stage phase `phase : Fin 4`. -/
def globalRound (s : Nat) (phase : Fin 4) : Nat :=
  4 * s + phase.val

/-- Conventional 1-indexed paper round number for stage `s` and intra-stage phase `phase`. -/
def paperRound (s : Nat) (phase : Fin 4) : Nat :=
  4 * s + phase.val + 1

/-- Distinct positive lock tag assigned to stage `s`; `0` represents an absent lock. -/
def stageTag (s : Nat) : Nat :=
  s + 1

/-- Rotating owner of stage `s` (paper stage `s + 1`), equal to `(s + 1) mod n`. -/
def owner {n : Nat} (hn : 0 < n) (s : Nat) : Fin n :=
  ⟨(s + 1) % n, Nat.mod_lt (s + 1) hn⟩

/-- Per-stage directed Boolean delivery masks (self-delivery explicitly permitted)
and per-round process activity indicator `alive r p`. -/
structure Schedule (n : Nat) where
  alive : Nat → Fin n → Bool
  mask1 : Nat → Fin n → Fin n → Bool
  mask2 : Nat → Fin n → Fin n → Bool
  mask3 : Nat → Fin n → Fin n → Bool
  mask4 : Nat → Fin n → Fin n → Bool

/-- Helper activity indicator from an optional completed-round count per process:
`none` means the process never crashes; `some k` means it is alive only for
global rounds `r < k`. -/
def aliveOfCut {n : Nat} (cut : Fin n → Option Nat) (r : Nat) (p : Fin n) : Bool :=
  match cut p with
  | none => true
  | some k => decide (r < k)

/-- Global protocol state at the start of a stage: per-process locks on `false`
and `true` (`0` = absent, positive = stage tag) and persistent one-shot external
decision outputs. -/
structure State (n : Nat) where
  locks : Fin n → Bool → Nat
  decided : Fin n → Option Bool

/-- Initial state before stage `0`: all locks absent (`0`), no process decided. -/
def initState (n : Nat) : State n where
  locks := fun _ _ => 0
  decided := fun _ => none

/-- A message from `src` to `dst` is delivered in a round iff both endpoints are
alive in that round and the directed link mask passes. -/
def delivered {n : Nat} (alive : Fin n → Bool) (mask : Fin n → Fin n → Bool)
    (src dst : Fin n) : Bool :=
  alive src && alive dst && mask src dst

theorem delivered_eq_true {n : Nat} {alive : Fin n → Bool}
    {mask : Fin n → Fin n → Bool} {src dst : Fin n} :
    delivered alive mask src dst = true ↔
      alive src = true ∧ alive dst = true ∧ mask src dst = true := by
  simp [delivered, and_assoc]

/-- A process approves Boolean value `v` iff it holds no lock on the opposite value `!v`. -/
def approves (locks : Bool → Nat) (v : Bool) : Bool :=
  decide (locks (!v) = 0)

theorem approves_eq_true (locks : Bool → Nat) (v : Bool) :
    approves locks v = true ↔ locks (!v) = 0 := by
  simp [approves]

/-- Round 1: distinct senders whose approval packet reaches `owner hn s` and who
approve value `v`. -/
def approvalSenders {n : Nat} (hn : 0 < n) (sched : Schedule n)
    (locks : Fin n → Bool → Nat) (s : Nat) (v : Bool) : Finset (Fin n) :=
  Finset.univ.filter fun p =>
    delivered (sched.alive (4 * s)) (sched.mask1 s) p (owner hn s) = true ∧
    approves (locks p) v = true

/-- Value `v` qualifies at stage `s` iff the owner receives at least `n - f`
distinct approvals for `v`. -/
def qualifies {n : Nat} (f : Nat) (hn : 0 < n) (sched : Schedule n)
    (locks : Fin n → Bool → Nat) (s : Nat) (v : Bool) : Bool :=
  decide (n - f ≤ (approvalSenders hn sched locks s v).card)

/-- Deterministic proposal chosen by `owner hn s` at the end of round 1 of stage `s`.
A nonalive owner cannot propose; if both values qualify, the tie favors `init o`. -/
def stageProposal {n : Nat} (f : Nat) (hn : 0 < n) (init : Fin n → Bool)
    (sched : Schedule n) (locks : Fin n → Bool → Nat) (s : Nat) : Option Bool :=
  let o := owner hn s
  if sched.alive (4 * s) o = false then
    none
  else
    let qFalse := qualifies f hn sched locks s false
    let qTrue := qualifies f hn sched locks s true
    if qFalse = true ∧ qTrue = true then
      some (init o)
    else if qFalse = true then
      some false
    else if qTrue = true then
      some true
    else
      none

/-- Round 2: proposal received by process `p` from `owner hn s` if both are alive
in round `4 * s + 1` and `mask2` delivers the message. -/
def receivedProposal {n : Nat} (hn : 0 < n) (sched : Schedule n)
    (prop : Option Bool) (s : Nat) (p : Fin n) : Option Bool :=
  if delivered (sched.alive (4 * s + 1)) (sched.mask2 s) (owner hn s) p = true then
    prop
  else
    none

/-- Post-round-2 locks: each living recipient of `some v` installs `stageTag s` on `v`
without clearing its opposite lock; non-recipients and nonalive processes freeze
their locks. -/
def postLock {n : Nat} (hn : 0 < n) (sched : Schedule n)
    (locks : Fin n → Bool → Nat) (prop : Option Bool) (s : Nat)
    (p : Fin n) (w : Bool) : Nat :=
  match receivedProposal hn sched prop s p with
  | some v => if w = v then stageTag s else locks p w
  | none => locks p w

/-- Round 3: distinct processes that installed the stage-`s` lock in round 2 and
whose ACK is delivered to `owner hn s` in round `4 * s + 2`. -/
def ackSenders {n : Nat} (hn : 0 < n) (sched : Schedule n)
    (prop : Option Bool) (s : Nat) : Finset (Fin n) :=
  Finset.univ.filter fun p =>
    (receivedProposal hn sched prop s p).isSome = true ∧
    delivered (sched.alive (4 * s + 2)) (sched.mask3 s) p (owner hn s) = true

/-- Successful decision attempt at stage `s`: `owner hn s` completes a decision on
its proposed value `v` iff it receives at least `f + 1` distinct ACKs in round 3. -/
def stageDecision {n : Nat} (f : Nat) (hn : 0 < n) (init : Fin n → Bool)
    (sched : Schedule n) (locks : Fin n → Bool → Nat) (s : Nat) : Option Bool :=
  let prop := stageProposal f hn init sched locks s
  match prop with
  | some v =>
    if f + 1 ≤ (ackSenders hn sched prop s).card then
      some v
    else
      none
  | none => none

/-- Round 4 clearing predicate: living recipient `p` drops its lock on `w` iff it
receives round-4 gossip from some living sender `q` carrying a strictly larger
post-round-2 tag on `!w`. -/
def gossipClears {n : Nat} (sched : Schedule n) (pl : Fin n → Bool → Nat)
    (s : Nat) (p : Fin n) (w : Bool) : Bool :=
  decide (∃ q : Fin n,
    delivered (sched.alive (4 * s + 3)) (sched.mask4 s) q p = true ∧
    pl p w < pl q (!w))

theorem gossipClears_eq_true {n : Nat} (sched : Schedule n) (pl : Fin n → Bool → Nat)
    (s : Nat) (p : Fin n) (w : Bool) :
    gossipClears sched pl s p w = true ↔
      ∃ q : Fin n,
        delivered (sched.alive (4 * s + 3)) (sched.mask4 s) q p = true ∧
        pl p w < pl q (!w) := by
  simp [gossipClears]

/-- Simultaneous end-of-stage lock update after round-4 gossip. Nonalive processes
receive no gossip and therefore preserve their locks. -/
def nextLocks {n : Nat} (sched : Schedule n) (pl : Fin n → Bool → Nat)
    (s : Nat) (p : Fin n) (w : Bool) : Nat :=
  if gossipClears sched pl s p w = true then 0 else pl p w

/-- Deterministic one-stage state transition from stage `s` to stage `s + 1`.
External output `decided` is one-shot and persistent across subsequent crashes,
while all stages continue executing the locking protocol. -/
def step {n : Nat} (f : Nat) (hn : 0 < n) (init : Fin n → Bool)
    (sched : Schedule n) (s : Nat) (st : State n) : State n :=
  let prop := stageProposal f hn init sched st.locks s
  let pl := postLock hn sched st.locks prop s
  let dec := stageDecision f hn init sched st.locks s
  let o := owner hn s
  { locks := nextLocks sched pl s
    decided := fun p =>
      if p = o then
        match st.decided p with
        | some v => some v
        | none => dec
      else
        st.decided p }

/-- Deterministic execution: `runState f hn init sched s` is the global state at
the beginning of stage `s` (after stages `0, ..., s - 1`). -/
def runState {n : Nat} (f : Nat) (hn : 0 < n) (init : Fin n → Bool)
    (sched : Schedule n) : Nat → State n
  | 0 => initState n
  | s + 1 => step f hn init sched s (runState f hn init sched s)

/-- Proposal formed by `owner hn s` in stage `s` of the execution. -/
def stageProposalAt {n : Nat} (f : Nat) (hn : 0 < n) (init : Fin n → Bool)
    (sched : Schedule n) (s : Nat) : Option Bool :=
  stageProposal f hn init sched (runState f hn init sched s).locks s

/-- Post-round-2 locks in stage `s` of the execution. -/
def postLockAt {n : Nat} (f : Nat) (hn : 0 < n) (init : Fin n → Bool)
    (sched : Schedule n) (s : Nat) : Fin n → Bool → Nat :=
  postLock hn sched (runState f hn init sched s).locks
    (stageProposalAt f hn init sched s) s

/-- Distinct ACK senders received by `owner hn s` in round 3 of stage `s`. -/
def ackSendersAt {n : Nat} (f : Nat) (hn : 0 < n) (init : Fin n → Bool)
    (sched : Schedule n) (s : Nat) : Finset (Fin n) :=
  ackSenders hn sched (stageProposalAt f hn init sched s) s

/-- Successful-attempt query: returns `some v` iff `owner hn s` completes a
decision attempt on `v` in round 3 of stage `s`. -/
def stageDecisionAt {n : Nat} (f : Nat) (hn : 0 < n) (init : Fin n → Bool)
    (sched : Schedule n) (s : Nat) : Option Bool :=
  stageDecision f hn init sched (runState f hn init sched s).locks s

theorem runState_succ_locks {n : Nat} (f : Nat) (hn : 0 < n) (init : Fin n → Bool)
    (sched : Schedule n) (s : Nat) :
    (runState f hn init sched (s + 1)).locks =
      nextLocks sched (postLockAt f hn init sched s) s :=
  rfl

theorem runState_succ_decided {n : Nat} (f : Nat) (hn : 0 < n) (init : Fin n → Bool)
    (sched : Schedule n) (s : Nat) (p : Fin n) :
    (runState f hn init sched (s + 1)).decided p =
      if p = owner hn s then
        match (runState f hn init sched s).decided p with
        | some v => some v
        | none => stageDecisionAt f hn init sched s
      else
        (runState f hn init sched s).decided p :=
  rfl

/-! ### Schedule Predicates for Liveness / Termination -/

/-- Crash permanence: once a process is nonalive in some round, it remains
nonalive in all later rounds. -/
def CrashPermanent {n : Nat} (sched : Schedule n) : Prop :=
  ∀ r₁ r₂ : Nat, ∀ p : Fin n, r₁ ≤ r₂ →
    sched.alive r₂ p = true → sched.alive r₁ p = true

theorem crashPermanent_of_aliveOfCut {n : Nat} (cut : Fin n → Option Nat)
    (sched : Schedule n) (h : sched.alive = aliveOfCut cut) :
    CrashPermanent sched := by
  intro r₁ r₂ p hle ha
  rw [h] at ha ⊢
  unfold aliveOfCut at ha ⊢
  cases hc : cut p with
  | none => rfl
  | some k =>
    simp [hc] at ha ⊢
    omega

/-- A survivor is a process that remains alive in every global round. -/
def IsSurvivor {n : Nat} (sched : Schedule n) (p : Fin n) : Prop :=
  ∀ r : Nat, sched.alive r p = true

/-- Decidable set of processes alive in global round `r`. -/
def aliveAt {n : Nat} (sched : Schedule n) (r : Nat) : Finset (Fin n) :=
  Finset.univ.filter fun p => sched.alive r p = true

/-- No process crashes at or after round `4 * s_stab` (stage `s_stab` is at or
after the final crash). -/
def NoCrashesFrom {n : Nat} (sched : Schedule n) (s_stab : Nat) : Prop :=
  ∀ p : Fin n, sched.alive (4 * s_stab) p = true →
    ∀ r : Nat, 4 * s_stab ≤ r → sched.alive r p = true

/-- At most `f` crashes: at least `n - f` processes remain alive at round `4 * s_stab`. -/
def SurvivorBound {n : Nat} (f : Nat) (sched : Schedule n) (s_stab : Nat) : Prop :=
  n - f ≤ (aliveAt sched (4 * s_stab)).card

/-- From stage `s_stab` onward, all four directed masks pass for every pair of
survivors (including self). -/
def EventualDelivery {n : Nat} (sched : Schedule n) (s_stab : Nat) : Prop :=
  ∀ s : Nat, s_stab ≤ s →
  ∀ p q : Fin n, IsSurvivor sched p → IsSurvivor sched q →
    sched.mask1 s p q = true ∧
    sched.mask2 s p q = true ∧
    sched.mask3 s p q = true ∧
    sched.mask4 s p q = true

theorem mem_aliveAt_iff_isSurvivor {n : Nat} {sched : Schedule n} {s_stab : Nat}
    (hperm : CrashPermanent sched) (hnc : NoCrashesFrom sched s_stab) (p : Fin n) :
    p ∈ aliveAt sched (4 * s_stab) ↔ IsSurvivor sched p := by
  constructor
  · intro hp r
    have h4 : sched.alive (4 * s_stab) p = true := (Finset.mem_filter.mp hp).2
    by_cases hr : r ≤ 4 * s_stab
    · exact hperm r (4 * s_stab) p hr h4
    · exact hnc p h4 r (by omega)
  · intro hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp (4 * s_stab)⟩

/-! ### Basic Transition Lemmas -/

theorem stageProposal_qualifies {n : Nat} {f : Nat} {hn : 0 < n}
    {init : Fin n → Bool} {sched : Schedule n} {locks : Fin n → Bool → Nat}
    {s : Nat} {v : Bool}
    (h : stageProposal f hn init sched locks s = some v) :
    sched.alive (4 * s) (owner hn s) = true ∧
    n - f ≤ (approvalSenders hn sched locks s v).card := by
  unfold stageProposal at h
  cases ha : sched.alive (4 * s) (owner hn s)
  · simp [ha] at h
  · cases hf : qualifies f hn sched locks s false <;>
    cases ht : qualifies f hn sched locks s true
    · simp [ha, hf, ht] at h
    · simp [ha, hf, ht] at h
      subst h
      exact ⟨rfl, by simpa [qualifies] using ht⟩
    · simp [ha, hf, ht] at h
      subst h
      exact ⟨rfl, by simpa [qualifies] using hf⟩
    · simp [ha, hf, ht] at h
      cases v
      · exact ⟨rfl, by simpa [qualifies] using hf⟩
      · exact ⟨rfl, by simpa [qualifies] using ht⟩

theorem stageProposal_isSome_of_qualifies {n : Nat} {f : Nat} {hn : 0 < n}
    {init : Fin n → Bool} {sched : Schedule n} {locks : Fin n → Bool → Nat}
    {s : Nat} {v : Bool}
    (ha : sched.alive (4 * s) (owner hn s) = true)
    (hcard : n - f ≤ (approvalSenders hn sched locks s v).card) :
    ∃ w : Bool, stageProposal f hn init sched locks s = some w := by
  have hq : qualifies f hn sched locks s v = true := by
    simp [qualifies, hcard]
  unfold stageProposal
  cases hf : qualifies f hn sched locks s false <;>
  cases ht : qualifies f hn sched locks s true
  · cases v <;> simp_all
  · exact ⟨true, by simp [ha]⟩
  · exact ⟨false, by simp [ha]⟩
  · exact ⟨init (owner hn s), by simp [ha]⟩

theorem stageProposal_ne_opp_of_unanimous {n : Nat} {f : Nat} {hn : 0 < n}
    {init : Fin n → Bool} {sched : Schedule n} {locks : Fin n → Bool → Nat}
    {s : Nat} {v₀ : Bool}
    (hinit : init (owner hn s) = v₀)
    (hle : (approvalSenders hn sched locks s (!v₀)).card ≤
      (approvalSenders hn sched locks s v₀).card) :
    stageProposal f hn init sched locks s ≠ some (!v₀) := by
  intro h
  have hq := stageProposal_qualifies h
  have ha : sched.alive (4 * s) (owner hn s) = true := hq.1
  have hq_opp : qualifies f hn sched locks s (!v₀) = true := by
    simp [qualifies, hq.2]
  have hq_v0 : qualifies f hn sched locks s v₀ = true := by
    simp [qualifies, Nat.le_trans hq.2 hle]
  cases v₀
  · simp only [Bool.not_false] at hq_opp h
    unfold stageProposal at h
    simp [ha, hq_v0, hq_opp, hinit] at h
  · simp only [Bool.not_true] at hq_opp h
    unfold stageProposal at h
    simp [ha, hq_v0, hq_opp, hinit] at h

theorem receivedProposal_eq_some {n : Nat} {hn : 0 < n} {sched : Schedule n}
    {prop : Option Bool} {s : Nat} {p : Fin n} {v : Bool}
    (h : receivedProposal hn sched prop s p = some v) :
    delivered (sched.alive (4 * s + 1)) (sched.mask2 s) (owner hn s) p = true ∧
    prop = some v := by
  unfold receivedProposal at h
  by_cases hd : delivered (sched.alive (4 * s + 1)) (sched.mask2 s) (owner hn s) p = true
  · rw [ite_eq_left hd] at h
    exact ⟨hd, h⟩
  · rw [ite_eq_right hd] at h
    cases h

theorem postLock_eq_or_eq_stageTag {n : Nat} (hn : 0 < n) (sched : Schedule n)
    (locks : Fin n → Bool → Nat) (prop : Option Bool) (s : Nat)
    (p : Fin n) (w : Bool) :
    postLock hn sched locks prop s p w = locks p w ∨
    (prop = some w ∧ postLock hn sched locks prop s p w = stageTag s) := by
  unfold postLock
  cases hr : receivedProposal hn sched prop s p with
  | none => left; rfl
  | some v =>
    by_cases hwv : w = v
    · right
      subst hwv
      exact ⟨(receivedProposal_eq_some hr).2, by simp⟩
    · left
      simp [hwv]

theorem postLockAt_eq_or_eq_stageTag {n : Nat} (f : Nat) (hn : 0 < n)
    (init : Fin n → Bool) (sched : Schedule n) (s : Nat) (p : Fin n) (w : Bool) :
    postLockAt f hn init sched s p w = (runState f hn init sched s).locks p w ∨
    (stageProposalAt f hn init sched s = some w ∧
      postLockAt f hn init sched s p w = stageTag s) :=
  postLock_eq_or_eq_stageTag hn sched (runState f hn init sched s).locks
    (stageProposalAt f hn init sched s) s p w

theorem stageDecision_eq_some {n : Nat} {f : Nat} {hn : 0 < n}
    {init : Fin n → Bool} {sched : Schedule n} {locks : Fin n → Bool → Nat}
    {s : Nat} {v : Bool}
    (h : stageDecision f hn init sched locks s = some v) :
    stageProposal f hn init sched locks s = some v ∧
    f + 1 ≤ (ackSenders hn sched (stageProposal f hn init sched locks s) s).card := by
  unfold stageDecision at h
  cases hp : stageProposal f hn init sched locks s with
  | none => simp [hp] at h
  | some u =>
    simp only [hp] at h
    by_cases hc : f + 1 ≤ (ackSenders hn sched (some u) s).card
    · simp only [hc, ite_true, Option.some.injEq] at h
      subst h
      exact ⟨rfl, hc⟩
    · simp [hc] at h

theorem stageDecision_eq_some_of_acks {n : Nat} {f : Nat} {hn : 0 < n}
    {init : Fin n → Bool} {sched : Schedule n} {locks : Fin n → Bool → Nat}
    {s : Nat} {v : Bool}
    (hp : stageProposal f hn init sched locks s = some v)
    (hc : f + 1 ≤ (ackSenders hn sched (some v) s).card) :
    stageDecision f hn init sched locks s = some v := by
  unfold stageDecision
  simp [hp, hc]

theorem postLock_of_mem_ackSenders {n : Nat} {hn : 0 < n} {sched : Schedule n}
    {locks : Fin n → Bool → Nat} {prop : Option Bool} {s : Nat} {p : Fin n} {v : Bool}
    (hp : prop = some v)
    (hmem : p ∈ ackSenders hn sched prop s) :
    postLock hn sched locks prop s p v = stageTag s := by
  have his : (receivedProposal hn sched prop s p).isSome = true :=
    (Finset.mem_filter.mp hmem).2.1
  cases hr : receivedProposal hn sched prop s p with
  | none => simp [hr] at his
  | some u =>
    have hpu : prop = some u := (receivedProposal_eq_some hr).2
    rw [hp] at hpu
    have huv : v = u := Option.some.inj hpu
    subst huv
    simp [postLock, hr]

theorem nextLocks_pos_iff {n : Nat} (sched : Schedule n) (pl : Fin n → Bool → Nat)
    (s : Nat) (p : Fin n) (w : Bool) :
    0 < nextLocks sched pl s p w ↔
      0 < pl p w ∧
      ∀ q : Fin n,
        delivered (sched.alive (4 * s + 3)) (sched.mask4 s) q p = true →
        pl q (!w) ≤ pl p w := by
  unfold nextLocks
  by_cases hgc : gossipClears sched pl s p w = true
  · simp only [hgc, ite_true]
    constructor
    · intro h; omega
    · rintro ⟨_, hall⟩
      rcases (gossipClears_eq_true sched pl s p w).mp hgc with ⟨q, hd, hlt⟩
      have hle := hall q hd
      omega
  · rw [ite_eq_right hgc]
    constructor
    · intro hpos
      refine ⟨hpos, fun q hd => ?_⟩
      by_contra hnot
      apply hgc
      exact (gossipClears_eq_true sched pl s p w).mpr ⟨q, hd, by omega⟩
    · intro h
      exact h.1

/-! ### Tag Provenance and Uniqueness -/

private theorem postLock_provenance_step {n : Nat} (f : Nat) (hn : 0 < n)
    (init : Fin n → Bool) (sched : Schedule n) (s : Nat)
    (ih : ∀ (p : Fin n) (v : Bool) {t : Nat},
      (runState f hn init sched s).locks p v = t → 0 < t →
      t ≤ s ∧ stageProposalAt f hn init sched (t - 1) = some v)
    (p : Fin n) (v : Bool) {t : Nat}
    (h : postLockAt f hn init sched s p v = t) (hpos : 0 < t) :
    t ≤ s + 1 ∧ stageProposalAt f hn init sched (t - 1) = some v := by
  rcases postLockAt_eq_or_eq_stageTag f hn init sched s p v with hkeep | ⟨hprop, htag⟩
  · rw [hkeep] at h
    have ⟨hle, hp⟩ := ih p v h hpos
    exact ⟨Nat.le_succ_of_le hle, hp⟩
  · rw [htag] at h
    unfold stageTag at h
    subst h
    exact ⟨le_rfl, by simpa using hprop⟩

/-- Every positive lock tag held at the start of stage `s` is at most `s` and
originated from the unique proposal at stage `t - 1`. -/
theorem lock_provenance {n : Nat} (f : Nat) (hn : 0 < n) (init : Fin n → Bool)
    (sched : Schedule n) :
    ∀ (s : Nat) (p : Fin n) (v : Bool) {t : Nat},
      (runState f hn init sched s).locks p v = t → 0 < t →
      t ≤ s ∧ stageProposalAt f hn init sched (t - 1) = some v := by
  intro s
  induction s with
  | zero =>
    intro p v t h hpos
    simp [runState, initState] at h
    omega
  | succ s ih =>
    intro p v t h hpos
    rw [runState_succ_locks] at h
    unfold nextLocks at h
    by_cases hgc : gossipClears sched (postLockAt f hn init sched s) s p v = true
    · simp [hgc] at h
      omega
    · rw [ite_eq_right hgc] at h
      exact postLock_provenance_step f hn init sched s ih p v h hpos

/-- Every positive post-round-2 lock tag at stage `s` is at most `s + 1` and
originated from the unique proposal at stage `t - 1`. -/
theorem postLock_provenance {n : Nat} (f : Nat) (hn : 0 < n) (init : Fin n → Bool)
    (sched : Schedule n) (s : Nat) (p : Fin n) (v : Bool) {t : Nat}
    (h : postLockAt f hn init sched s p v = t) (hpos : 0 < t) :
    t ≤ s + 1 ∧ stageProposalAt f hn init sched (t - 1) = some v :=
  postLock_provenance_step f hn init sched s (lock_provenance f hn init sched s) p v h hpos

/-- Two processes carrying the same positive post-round-2 tag must lock the same value. -/
theorem postLock_same_tag_eq {n : Nat} (f : Nat) (hn : 0 < n) (init : Fin n → Bool)
    (sched : Schedule n) (s : Nat) (p q : Fin n) (v w : Bool)
    (hpos : 0 < postLockAt f hn init sched s p v)
    (heq : postLockAt f hn init sched s p v = postLockAt f hn init sched s q w) :
    v = w := by
  have hv := (postLock_provenance f hn init sched s p v rfl hpos).2
  have hw := (postLock_provenance f hn init sched s q w heq.symm hpos).2
  rw [hv] at hw
  exact Option.some.inj hw

/-! ### Safety: Uniform Agreement -/

/-- After an `f + 1`-ACK decision of `v` at stage `s₀`, that witness set preserves
locks on `v` with tag at least `stageTag s₀` forever, and no later stage proposes `!v`. -/
theorem decision_persistence_and_no_opp {n : Nat} (f : Nat) (hn : 0 < n)
    (init : Fin n → Bool) (sched : Schedule n) {s₀ : Nat} {v : Bool}
    (hdec : stageDecisionAt f hn init sched s₀ = some v) :
    ∀ k : Nat,
      (∀ p ∈ ackSendersAt f hn init sched s₀,
        stageTag s₀ ≤ (runState f hn init sched (s₀ + 1 + k)).locks p v) ∧
      (∀ j : Nat, j < k →
        stageProposalAt f hn init sched (s₀ + 1 + j) ≠ some (!v)) := by
  have hdec' := stageDecision_eq_some hdec
  have hprop0 : stageProposalAt f hn init sched s₀ = some v := hdec'.1
  have hWcard : f + 1 ≤ (ackSendersAt f hn init sched s₀).card := hdec'.2
  have hW_post0 : ∀ p ∈ ackSendersAt f hn init sched s₀,
      postLockAt f hn init sched s₀ p v = stageTag s₀ := fun p hp =>
    postLock_of_mem_ackSenders hprop0 hp
  have hbase : ∀ p ∈ ackSendersAt f hn init sched s₀,
      stageTag s₀ ≤ (runState f hn init sched (s₀ + 1)).locks p v := by
    intro p hp
    rw [runState_succ_locks]
    unfold nextLocks
    by_cases hgc : gossipClears sched (postLockAt f hn init sched s₀) s₀ p v = true
    · exfalso
      rcases (gossipClears_eq_true _ _ _ _ _).mp hgc with ⟨q, _, hlt⟩
      rw [hW_post0 p hp] at hlt
      have hpos : 0 < postLockAt f hn init sched s₀ q (!v) := by
        unfold stageTag at hlt
        omega
      have hle := (postLock_provenance f hn init sched s₀ q (!v) rfl hpos).1
      unfold stageTag at hlt
      omega
    · rw [ite_eq_right hgc]
      rw [hW_post0 p hp]
  intro k
  induction k with
  | zero =>
    refine ⟨by simpa using hbase, fun j hj => by omega⟩
  | succ k ih =>
    rcases ih with ⟨ihW, ihNoOpp⟩
    set s := s₀ + 1 + k with hs_def
    have hNoOpp_s : stageProposalAt f hn init sched s ≠ some (!v) := by
      intro hprop_opp
      have hqual := (stageProposal_qualifies hprop_opp).2
      set A := approvalSenders hn sched (runState f hn init sched s).locks s (!v)
      set W := ackSendersAt f hn init sched s₀
      have hqual' : n - f ≤ A.card := hqual
      have hWcard' : f + 1 ≤ W.card := hWcard
      have hdisj : Disjoint A W := by
        rw [Finset.disjoint_left]
        intro p hpA hpW
        have happ : approves ((runState f hn init sched s).locks p) (!v) = true :=
          (Finset.mem_filter.mp hpA).2.2
        have hzero : (runState f hn init sched s).locks p v = 0 := by
          have h := (approves_eq_true _ _).mp happ
          simpa using h
        have hge := ihW p hpW
        unfold stageTag at hge
        omega
      have hcard : A.card + W.card ≤ n := by
        calc A.card + W.card
            = (A ∪ W).card := (Finset.card_union_of_disjoint hdisj).symm
          _ ≤ Fintype.card (Fin n) := Finset.card_le_univ (A ∪ W)
          _ = n := Fintype.card_fin n
      omega
    have hNoOpp_succ : ∀ j : Nat, j < k + 1 →
        stageProposalAt f hn init sched (s₀ + 1 + j) ≠ some (!v) := by
      intro j hj
      by_cases hjk : j < k
      · exact ihNoOpp j hjk
      · have hjeq : j = k := by omega
        subst hjeq
        exact hNoOpp_s
    have hpostW : ∀ p ∈ ackSendersAt f hn init sched s₀,
        stageTag s₀ ≤ postLockAt f hn init sched s p v := by
      intro p hp
      rcases postLockAt_eq_or_eq_stageTag f hn init sched s p v with hkeep | ⟨_, htag⟩
      · rw [hkeep]
        exact ihW p hp
      · rw [htag]
        unfold stageTag
        omega
    have hnextW : ∀ p ∈ ackSendersAt f hn init sched s₀,
        stageTag s₀ ≤ (runState f hn init sched (s + 1)).locks p v := by
      intro p hp
      rw [runState_succ_locks]
      unfold nextLocks
      by_cases hgc : gossipClears sched (postLockAt f hn init sched s) s p v = true
      · exfalso
        rcases (gossipClears_eq_true _ _ _ _ _).mp hgc with ⟨q, _, hlt⟩
        have hge := hpostW p hp
        have hpos : 0 < postLockAt f hn init sched s q (!v) := by
          unfold stageTag at hge
          omega
        have hprov := postLock_provenance f hn init sched s q (!v) rfl hpos
        set t := postLockAt f hn init sched s q (!v) with ht_def
        have hle : t ≤ s + 1 := hprov.1
        have hprop_t : stageProposalAt f hn init sched (t - 1) = some (!v) := hprov.2
        set j := t - 1 - (s₀ + 1) with hj_def
        have hj_lt : j < k + 1 := by
          unfold stageTag at hge
          omega
        have hj_eq : s₀ + 1 + j = t - 1 := by
          unfold stageTag at hge
          omega
        rw [← hj_eq] at hprop_t
        exact hNoOpp_succ j hj_lt hprop_t
      · rw [ite_eq_right hgc]
        exact hpostW p hp
    have hs_succ : s₀ + 1 + (k + 1) = s + 1 := by omega
    rw [hs_succ]
    exact ⟨hnextW, hNoOpp_succ⟩

/-- Uniform agreement across all stage completions (regardless of subsequent crashes,
stabilization, or `n > 2 * f`). -/
theorem uniform_agreement {n : Nat} (f : Nat) (hn : 0 < n) (init : Fin n → Bool)
    (sched : Schedule n) {s₁ s₂ : Nat} {v₁ v₂ : Bool}
    (h₁ : stageDecisionAt f hn init sched s₁ = some v₁)
    (h₂ : stageDecisionAt f hn init sched s₂ = some v₂) :
    v₁ = v₂ := by
  by_cases heq : s₁ = s₂
  · subst heq
    rw [h₁] at h₂
    exact Option.some.inj h₂
  · by_cases hlt : s₁ < s₂
    · have hprop₂ : stageProposalAt f hn init sched s₂ = some v₂ :=
        (stageDecision_eq_some h₂).1
      have hno := (decision_persistence_and_no_opp f hn init sched h₁ (s₂ - s₁)).2
        (s₂ - s₁ - 1) (by omega)
      have hs₂ : s₁ + 1 + (s₂ - s₁ - 1) = s₂ := by omega
      rw [hs₂, hprop₂] at hno
      cases v₁ <;> cases v₂ <;> simp_all
    · have hgt : s₂ < s₁ := by omega
      have hprop₁ : stageProposalAt f hn init sched s₁ = some v₁ :=
        (stageDecision_eq_some h₁).1
      have hno := (decision_persistence_and_no_opp f hn init sched h₂ (s₁ - s₂)).2
        (s₁ - s₂ - 1) (by omega)
      have hs₁ : s₂ + 1 + (s₁ - s₂ - 1) = s₁ := by omega
      rw [hs₁, hprop₁] at hno
      cases v₁ <;> cases v₂ <;> simp_all

/-! ### Safety: Unanimous Validity -/

/-- Under unanimous input `v₀`, no lock on `!v₀` is ever created and no stage
ever proposes `!v₀`. -/
theorem no_opp_lock_of_unanimous {n : Nat} (f : Nat) (hn : 0 < n)
    (init : Fin n → Bool) (sched : Schedule n) {v₀ : Bool}
    (huniv : ∀ p : Fin n, init p = v₀) :
    ∀ s : Nat,
      (∀ p : Fin n, (runState f hn init sched s).locks p (!v₀) = 0) ∧
      stageProposalAt f hn init sched s ≠ some (!v₀) := by
  have hstep_prop : ∀ s : Nat,
      (∀ p : Fin n, (runState f hn init sched s).locks p (!v₀) = 0) →
      stageProposalAt f hn init sched s ≠ some (!v₀) := by
    intro s hzero
    have hsub :
        approvalSenders hn sched (runState f hn init sched s).locks s (!v₀) ⊆
        approvalSenders hn sched (runState f hn init sched s).locks s v₀ := by
      intro p hp
      have hdel : delivered (sched.alive (4 * s)) (sched.mask1 s) p (owner hn s) = true :=
        (Finset.mem_filter.mp hp).2.1
      have happ : approves ((runState f hn init sched s).locks p) v₀ = true :=
        (approves_eq_true _ _).mpr (hzero p)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, hdel, happ⟩
    exact stageProposal_ne_opp_of_unanimous (huniv (owner hn s)) (Finset.card_le_card hsub)
  have hlocks : ∀ s : Nat, ∀ p : Fin n, (runState f hn init sched s).locks p (!v₀) = 0 := by
    intro s
    induction s with
    | zero =>
      intro p
      rfl
    | succ s ih =>
      have hno_prop := hstep_prop s ih
      intro p
      rw [runState_succ_locks]
      unfold nextLocks
      by_cases hgc : gossipClears sched (postLockAt f hn init sched s) s p (!v₀) = true
      · simp [hgc]
      · rw [ite_eq_right hgc]
        rcases postLockAt_eq_or_eq_stageTag f hn init sched s p (!v₀) with hkeep | ⟨hprop, _⟩
        · rw [hkeep]
          exact ih p
        · exact absurd hprop hno_prop
  intro s
  exact ⟨hlocks s, hstep_prop s (hlocks s)⟩

/-- Unanimous validity: if all processes start with `v₀`, every decision equals `v₀`. -/
theorem unanimous_validity {n : Nat} (f : Nat) (hn : 0 < n) (init : Fin n → Bool)
    (sched : Schedule n) {s : Nat} {v₀ v : Bool}
    (huniv : ∀ p : Fin n, init p = v₀)
    (hdec : stageDecisionAt f hn init sched s = some v) :
    v = v₀ := by
  have hprop : stageProposalAt f hn init sched s = some v :=
    (stageDecision_eq_some hdec).1
  have hno := (no_opp_lock_of_unanimous f hn init sched huniv s).2
  rw [hprop] at hno
  cases v <;> cases v₀ <;> simp_all

/-- Strong validity corollary for binary inputs: every decided value is the initial
value of some process. -/
theorem validity_some_initial {n : Nat} (f : Nat) (hn : 0 < n) (init : Fin n → Bool)
    (sched : Schedule n) {s : Nat} {v : Bool}
    (hdec : stageDecisionAt f hn init sched s = some v) :
    ∃ p : Fin n, init p = v := by
  by_contra h
  have huniv : ∀ p : Fin n, init p = !v := by
    intro p
    have hne : init p ≠ v := fun hp => h ⟨p, hp⟩
    cases hpi : init p <;> cases v <;> simp_all
  have heq := unanimous_validity f hn init sched huniv hdec
  cases v <;> simp at heq

/-! ### One-Shot External Output Lemmas -/

theorem decided_mono {n : Nat} {f : Nat} {hn : 0 < n}
    {init : Fin n → Bool} {sched : Schedule n} {t t' : Nat} {p : Fin n} {v : Bool}
    (h : (runState f hn init sched t).decided p = some v) (hle : t ≤ t') :
    (runState f hn init sched t').decided p = some v := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => simpa using h
  | succ d ih =>
    have hstep : t + (d + 1) = (t + d) + 1 := by omega
    rw [hstep, runState_succ_decided]
    by_cases ho : p = owner hn (t + d)
    · rw [ite_eq_left ho]
      simp [ih]
    · rw [ite_eq_right ho]
      exact ih

theorem decided_implies_stageDecision {n : Nat} {f : Nat} {hn : 0 < n}
    {init : Fin n → Bool} {sched : Schedule n} {t : Nat} {p : Fin n} {v : Bool}
    (h : (runState f hn init sched t).decided p = some v) :
    ∃ s : Nat, s < t ∧ owner hn s = p ∧ stageDecisionAt f hn init sched s = some v := by
  induction t with
  | zero =>
    simp [runState, initState] at h
  | succ t ih =>
    rw [runState_succ_decided] at h
    by_cases ho : p = owner hn t
    · rw [ite_eq_left ho] at h
      cases hd : (runState f hn init sched t).decided p with
      | none =>
        rw [hd] at h
        exact ⟨t, Nat.lt_succ_self t, ho.symm, h⟩
      | some w =>
        rw [hd] at h
        have hweq : w = v := Option.some.inj h
        subst hweq
        rcases ih hd with ⟨s, hst, hos, hdecs⟩
        exact ⟨s, Nat.lt_succ_of_lt hst, hos, hdecs⟩
    · rw [ite_eq_right ho] at h
      rcases ih h with ⟨s, hst, hos, hdecs⟩
      exact ⟨s, Nat.lt_succ_of_lt hst, hos, hdecs⟩

theorem stageDecision_implies_decided {n : Nat} {f : Nat} {hn : 0 < n}
    {init : Fin n → Bool} {sched : Schedule n} {s : Nat} {v : Bool}
    (hdec : stageDecisionAt f hn init sched s = some v) :
    (runState f hn init sched (s + 1)).decided (owner hn s) = some v := by
  rw [runState_succ_decided, ite_eq_left rfl]
  cases hd : (runState f hn init sched s).decided (owner hn s) with
  | none => exact hdec
  | some w =>
    rcases decided_implies_stageDecision hd with ⟨s', _, _, hdec'⟩
    have heq := uniform_agreement f hn init sched hdec' hdec
    subst heq
    rfl

/-- Explicit first-output characterization: if `s` is the earliest stage owned by `p`
that completes a decision attempt with `v`, then `p`'s one-shot output is `none`
through stage `s` and `some v` at every later stage. -/
theorem decided_is_first_completion {n : Nat} (f : Nat) (hn : 0 < n)
    (init : Fin n → Bool) (sched : Schedule n) {p : Fin n} {s : Nat} {v : Bool}
    (ho : owner hn s = p)
    (hdec : stageDecisionAt f hn init sched s = some v)
    (hfirst : ∀ s' : Nat, s' < s → owner hn s' = p →
      stageDecisionAt f hn init sched s' = none) :
    (∀ t : Nat, t ≤ s → (runState f hn init sched t).decided p = none) ∧
    (∀ t : Nat, s < t → (runState f hn init sched t).decided p = some v) := by
  constructor
  · intro t ht
    cases hd : (runState f hn init sched t).decided p with
    | none => rfl
    | some w =>
      rcases decided_implies_stageDecision hd with ⟨s', hs't, ho', hdec'⟩
      have hnone := hfirst s' (by omega) ho'
      rw [hnone] at hdec'
      cases hdec'
  · intro t ht
    have hstep : (runState f hn init sched (s + 1)).decided p = some v := by
      rw [← ho]
      exact stageDecision_implies_decided hdec
    exact decided_mono hstep (by omega)

theorem uniform_agreement_decided {n : Nat} (f : Nat) (hn : 0 < n) (init : Fin n → Bool)
    (sched : Schedule n) {t₁ t₂ : Nat} {p₁ p₂ : Fin n} {v₁ v₂ : Bool}
    (h₁ : (runState f hn init sched t₁).decided p₁ = some v₁)
    (h₂ : (runState f hn init sched t₂).decided p₂ = some v₂) :
    v₁ = v₂ := by
  rcases decided_implies_stageDecision h₁ with ⟨s₁, _, _, hd₁⟩
  rcases decided_implies_stageDecision h₂ with ⟨s₂, _, _, hd₂⟩
  exact uniform_agreement f hn init sched hd₁ hd₂

theorem unanimous_validity_decided {n : Nat} (f : Nat) (hn : 0 < n) (init : Fin n → Bool)
    (sched : Schedule n) {t : Nat} {p : Fin n} {v₀ v : Bool}
    (huniv : ∀ q : Fin n, init q = v₀)
    (hdec : (runState f hn init sched t).decided p = some v) :
    v = v₀ := by
  rcases decided_implies_stageDecision hdec with ⟨s, _, _, hd⟩
  exact unanimous_validity f hn init sched huniv hd

theorem validity_some_initial_decided {n : Nat} (f : Nat) (hn : 0 < n) (init : Fin n → Bool)
    (sched : Schedule n) {t : Nat} {p : Fin n} {v : Bool}
    (hdec : (runState f hn init sched t).decided p = some v) :
    ∃ q : Fin n, init q = v := by
  rcases decided_implies_stageDecision hdec with ⟨s, _, _, hd⟩
  exact validity_some_initial f hn init sched hd

/-! ### Liveness: Cleanup and Termination -/

/-- Two-holder gossip cleanup: if `p` and `q` mutually deliver round-4 gossip in
stage `s`, they cannot simultaneously exit stage `s` holding positive locks on
opposite values. -/
theorem two_holder_cleanup {n : Nat} (f : Nat) (hn : 0 < n) (init : Fin n → Bool)
    (sched : Schedule n) (s : Nat) {p q : Fin n}
    (hqp : delivered (sched.alive (4 * s + 3)) (sched.mask4 s) q p = true)
    (hpq : delivered (sched.alive (4 * s + 3)) (sched.mask4 s) p q = true)
    (hp : 0 < (runState f hn init sched (s + 1)).locks p false)
    (hq : 0 < (runState f hn init sched (s + 1)).locks q true) :
    False := by
  rw [runState_succ_locks, nextLocks_pos_iff] at hp hq
  have h1 : postLockAt f hn init sched s q true ≤ postLockAt f hn init sched s p false :=
    hp.2 q hqp
  have h2 : postLockAt f hn init sched s p false ≤ postLockAt f hn init sched s q true :=
    hq.2 p hpq
  have heq : postLockAt f hn init sched s p false = postLockAt f hn init sched s q true :=
    Nat.le_antisymm h2 h1
  have hbool := postLock_same_tag_eq f hn init sched s p q false true hp.1 heq
  cases hbool

/-- After any stage `s` whose round-4 gossip delivers all pairs among `S`, there is
a Boolean value acceptable to every member of `S` at the start of stage `s + 1`. -/
theorem cleanup_exists_acceptable_value {n : Nat} (f : Nat) (hn : 0 < n)
    (init : Fin n → Bool) (sched : Schedule n) (s : Nat) (S : Finset (Fin n))
    (halive : ∀ p ∈ S, sched.alive (4 * s + 3) p = true)
    (hmask : ∀ p ∈ S, ∀ q ∈ S, sched.mask4 s p q = true) :
    ∃ v : Bool, ∀ p ∈ S, (runState f hn init sched (s + 1)).locks p (!v) = 0 := by
  by_cases hfalse : ∀ p ∈ S, (runState f hn init sched (s + 1)).locks p false = 0
  · exact ⟨true, hfalse⟩
  · push Not at hfalse
    rcases hfalse with ⟨p, hpS, hpne⟩
    refine ⟨false, fun q hqS => ?_⟩
    by_contra hqne
    have hqp : delivered (sched.alive (4 * s + 3)) (sched.mask4 s) q p = true :=
      delivered_eq_true.mpr ⟨halive q hqS, halive p hpS, hmask q hqS p hpS⟩
    have hpq : delivered (sched.alive (4 * s + 3)) (sched.mask4 s) p q = true :=
      delivered_eq_true.mpr ⟨halive p hpS, halive q hqS, hmask p hpS q hqS⟩
    exact two_holder_cleanup f hn init sched s hqp hpq
      (Nat.pos_of_ne_zero hpne) (Nat.pos_of_ne_zero hqne)

/-- Any stage `s + 1` strictly after the stabilization stage `s_stab` whose owner
survives completes a decision attempt. -/
theorem stable_stage_decides {n : Nat} (f : Nat) (hn : 0 < n) (init : Fin n → Bool)
    (sched : Schedule n) {s_stab s : Nat}
    (hs : s_stab ≤ s)
    (hres : 2 * f < n)
    (hperm : CrashPermanent sched)
    (hnc : NoCrashesFrom sched s_stab)
    (hbound : SurvivorBound f sched s_stab)
    (hdeliv : EventualDelivery sched s_stab)
    (ho : IsSurvivor sched (owner hn (s + 1))) :
    ∃ v : Bool, stageDecisionAt f hn init sched (s + 1) = some v := by
  set S := aliveAt sched (4 * s_stab) with hS_def
  have hS_surv : ∀ p ∈ S, IsSurvivor sched p := fun p hp =>
    (mem_aliveAt_iff_isSurvivor hperm hnc p).mp hp
  have hclean_all := cleanup_exists_acceptable_value f hn init sched s S
    (fun p hp => hS_surv p hp (4 * s + 3))
    (fun p hp q hq => (hdeliv s hs p q (hS_surv p hp) (hS_surv q hq)).2.2.2)
  rcases hclean_all with ⟨v₀, hclean⟩
  have hsub_app :
      S ⊆ approvalSenders hn sched (runState f hn init sched (s + 1)).locks (s + 1) v₀ := by
    intro p hp
    have hps : IsSurvivor sched p := hS_surv p hp
    have hdel : delivered (sched.alive (4 * (s + 1))) (sched.mask1 (s + 1))
        p (owner hn (s + 1)) = true :=
      delivered_eq_true.mpr
        ⟨hps (4 * (s + 1)), ho (4 * (s + 1)),
         (hdeliv (s + 1) (by omega) p (owner hn (s + 1)) hps ho).1⟩
    have happ : approves ((runState f hn init sched (s + 1)).locks p) v₀ = true :=
      (approves_eq_true _ _).mpr (hclean p hp)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, hdel, happ⟩
  have hcard_app :
      n - f ≤ (approvalSenders hn sched (runState f hn init sched (s + 1)).locks (s + 1) v₀).card :=
    Nat.le_trans hbound (Finset.card_le_card hsub_app)
  rcases stageProposal_isSome_of_qualifies (ho (4 * (s + 1))) hcard_app with ⟨w, hprop⟩
  change stageProposalAt f hn init sched (s + 1) = some w at hprop
  have hsub_ack : S ⊆ ackSendersAt f hn init sched (s + 1) := by
    intro p hp
    have hps : IsSurvivor sched p := hS_surv p hp
    have hdel2 : delivered (sched.alive (4 * (s + 1) + 1)) (sched.mask2 (s + 1))
        (owner hn (s + 1)) p = true :=
      delivered_eq_true.mpr
        ⟨ho (4 * (s + 1) + 1), hps (4 * (s + 1) + 1),
         (hdeliv (s + 1) (by omega) (owner hn (s + 1)) p ho hps).2.1⟩
    have hrecv :
        (receivedProposal hn sched (stageProposalAt f hn init sched (s + 1)) (s + 1) p).isSome = true := by
      unfold receivedProposal
      rw [ite_eq_left hdel2, hprop]
      rfl
    have hdel3 : delivered (sched.alive (4 * (s + 1) + 2)) (sched.mask3 (s + 1))
        p (owner hn (s + 1)) = true :=
      delivered_eq_true.mpr
        ⟨hps (4 * (s + 1) + 2), ho (4 * (s + 1) + 2),
         (hdeliv (s + 1) (by omega) p (owner hn (s + 1)) hps ho).2.2.1⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, hrecv, hdel3⟩
  have hS_le_ack : S.card ≤ (ackSendersAt f hn init sched (s + 1)).card :=
    Finset.card_le_card hsub_ack
  have hbound' : n - f ≤ S.card := hbound
  have hacks : f + 1 ≤ (ackSendersAt f hn init sched (s + 1)).card := by omega
  have hacks' : f + 1 ≤ (ackSenders hn sched (some w) (s + 1)).card := by
    simpa [ackSendersAt, hprop] using hacks
  exact ⟨w, stageDecision_eq_some_of_acks hprop hacks'⟩

/-- Termination (Lemma 25.26): with `2 * f < n`, at most `f` crashes, crash
permanence, and eventual full survivor delivery from stage `s_stab`, every
surviving process `p` owns a stage `s > s_stab` in which it completes a decision. -/
theorem termination {n : Nat} (f : Nat) (hn : 0 < n) (init : Fin n → Bool)
    (sched : Schedule n) (s_stab : Nat)
    (hres : 2 * f < n)
    (hperm : CrashPermanent sched)
    (hnc : NoCrashesFrom sched s_stab)
    (hbound : SurvivorBound f sched s_stab)
    (hdeliv : EventualDelivery sched s_stab)
    (p : Fin n) (hp : IsSurvivor sched p) :
    ∃ s : Nat, ∃ v : Bool,
      s_stab < s ∧
      owner hn s = p ∧
      stageDecisionAt f hn init sched s = some v := by
  have hmul : s_stab + 2 ≤ n * (s_stab + 2) := Nat.le_mul_of_pos_left (s_stab + 2) hn
  set t := n * (s_stab + 2) + p.val - 1 with ht_def
  have ht_gt : s_stab < t := by omega
  have hs_ge : s_stab ≤ t - 1 := by omega
  have hs_succ : (t - 1) + 1 = t := by omega
  have howner : owner hn t = p := by
    apply Fin.ext
    unfold owner
    dsimp only
    have ht1 : t + 1 = n * (s_stab + 2) + p.val := by omega
    rw [ht1, Nat.mul_add_mod, Nat.mod_eq_of_lt p.isLt]
  have ho_surv : IsSurvivor sched (owner hn ((t - 1) + 1)) := by
    rw [hs_succ, howner]
    exact hp
  rcases stable_stage_decides f hn init sched hs_ge hres hperm hnc hbound hdeliv ho_surv with
    ⟨v, hdec⟩
  rw [hs_succ] at hdec
  exact ⟨t, v, ht_gt, howner, hdec⟩

/-- One-shot output termination: every surviving process eventually records an
external decision in `State.decided` (and keeps it forever by `decided_mono`). -/
theorem termination_decided {n : Nat} (f : Nat) (hn : 0 < n) (init : Fin n → Bool)
    (sched : Schedule n) (s_stab : Nat)
    (hres : 2 * f < n)
    (hperm : CrashPermanent sched)
    (hnc : NoCrashesFrom sched s_stab)
    (hbound : SurvivorBound f sched s_stab)
    (hdeliv : EventualDelivery sched s_stab)
    (p : Fin n) (hp : IsSurvivor sched p) :
    ∃ t : Nat, ∃ v : Bool,
      (runState f hn init sched t).decided p = some v := by
  rcases termination f hn init sched s_stab hres hperm hnc hbound hdeliv p hp with
    ⟨s, v, _, ho, hdec⟩
  refine ⟨s + 1, v, ?_⟩
  rw [← ho]
  exact stageDecision_implies_decided hdec

/-- Lemma 25.26 at the external output. The crash cutoff required by the
clean-stage proof exists for every finite crash-stop schedule. The given
delivery cutoff can be earlier than the final crash. -/
theorem eventual_delivery_consensus {n : Nat} (f : Nat) (hn : 0 < n)
    (init : Fin n → Bool) (sched : Schedule n) (deliveryCutoff : Nat)
    (hres : 2 * f < n) (hperm : CrashPermanent sched)
    (hbound : n - f ≤ (@Finset.filter (Fin n) (IsSurvivor sched) (fun _ => Classical.propDecidable _) Finset.univ).card)
    (hdeliv : EventualDelivery sched deliveryCutoff)
    (p : Fin n) (hp : IsSurvivor sched p) :
    ∃ t : Nat, ∃ v : Bool, (runState f hn init sched t).decided p = some v := by
  classical
  have cutoff (q : Fin n) : ∃ r, sched.alive r q = true → IsSurvivor sched q := by
    by_cases hq : IsSurvivor sched q
    · exact ⟨0, fun _ => hq⟩
    · obtain ⟨r, hr⟩ := not_forall.mp hq
      exact ⟨r, fun alive => (hr alive).elim⟩
  choose first hfirst using cutoff
  let stable := max deliveryCutoff (Finset.univ.sup first)
  have survivors (q : Fin n) (hq : sched.alive (4 * stable) q = true) :
      IsSurvivor sched q := by
    apply hfirst q
    apply hperm _ _ q _ hq
    have hle : first q ≤ stable :=
      (Finset.le_sup (f := first) (Finset.mem_univ q)).trans (le_max_right _ _)
    omega
  have hs : NoCrashesFrom sched stable := fun q hq r _ => survivors q hq r
  have hcard : SurvivorBound f sched stable := by
    have hsets : aliveAt sched (4 * stable) = Finset.univ.filter (IsSurvivor sched) := by
      ext q
      simp only [aliveAt, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨survivors q, fun hq => hq _⟩
    simpa [SurvivorBound, hsets] using hbound
  exact termination_decided f hn init sched stable hres hperm hs hcard
    (fun s hs => hdeliv s ((le_max_left _ _).trans hs)) p hp

end DistributedAlgorithms.IOA.EventualRoundLocking
