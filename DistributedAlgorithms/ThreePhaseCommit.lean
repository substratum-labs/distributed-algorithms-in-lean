import DistributedAlgorithms.TwoPhaseCommit

/-! # Three-phase commit under stopping failures

Lynch, *Distributed Algorithms*, §7.3.3, pp. 185–189. At boundary `t`,
`phase t` selects the next wire round. A triple belongs to participant
`t / 3`. Votes are private inputs. Reports and announcements carry the
sender's status. A stopping sender can release a fragment and skips its update.
-/

namespace DistributedAlgorithms.ThreePhaseCommit

open StoppingConsensus (live emitted)
open StoppingRounds (Execution Program)

inductive Status where
  | uncertain | ready | abort | commit
  deriving DecidableEq, Repr, Inhabited

open Status

def decision : Status → Option Bool
  | abort => some false
  | commit => some true
  | _ => none

/-- A decided participant still sends. Its own record is absorbing. -/
def adopt (old proposed : Status) : Status :=
  match old with
  | abort => abort
  | commit => commit
  | _ => proposed

inductive Message where
  | vote (yes : Bool)
  | report (status : Status)
  | announceReady | announceAbort | announceCommit
  deriving DecidableEq, Repr

inductive Phase (n : Nat) where
  | votes (c : Fin n)
  | reports (c : Fin n)
  | broadcast (c : Fin n) (last : Bool)
  | halt
  deriving DecidableEq

variable {n : Nat}

def phase (n t : Nat) : Phase n :=
  if h : t / 3 < n then
    let c : Fin n := ⟨t / 3, h⟩
    if t % 3 = 0 then (if t = 0 then .votes c else .reports c)
    else .broadcast c (t % 3 == 2)
  else .halt

/-- The middle round announces ready or an existing decision. The last
round repeats commit only. -/
def signal (last : Bool) (s : Status) : Option Message :=
  match s with
  | commit => some .announceCommit
  | ready => if last then none else some .announceReady
  | abort => if last then none else some .announceAbort
  | uncertain => none

def offer (ph : Phase n) (u v : Fin n) (yes : Bool) (s : Status) : Option Message :=
  match ph with
  | .votes c => if v = c ∧ u ≠ c then some (.vote yes) else none
  | .reports c => if v = c ∧ u ≠ c then some (.report s) else none
  | .broadcast c last => if u = c ∧ v ≠ c then signal last s else none
  | .halt => none

def allYes (c : Fin n) (yes : Bool) (box : Fin n → Option Message) : Bool :=
  yes && decide (∀ u, u ≠ c → box u = some (.vote true))

/-- The coordinator counts its own status locally. Empty report slots
contribute no status. A poll with only uncertain reports resolves to abort. -/
def heard (own : Status) (box : Fin n → Option Message) (s : Status) : Bool :=
  decide (own = s ∨ ∃ u, box u = some (.report s))

def recover (own : Status) (box : Fin n → Option Message) : Status :=
  if heard own box abort then abort
  else if heard own box commit then commit
  else if heard own box ready then ready else abort

def receive (own : Status) : Option Message → Status
  | some .announceReady => ready
  | some .announceAbort => abort
  | some .announceCommit => commit
  | _ => own

def update (ph : Phase n) (q : Fin n) (yes : Bool) (own : Status)
    (box : Fin n → Option Message) : Status :=
  adopt own <| match ph with
  | .votes c => if q = c then (if allYes c yes box then ready else abort)
                else (if yes then own else abort)
  | .reports c => if q = c then recover own box else own
  | .broadcast c last =>
    if q = c then (if last = false ∧ own = ready then commit else own)
    else receive own (box c)
  | .halt => own

def program (n : Nat) : Program n (Bool × Status) Message where
  init _ yes := (yes, uncertain)
  send t u v own := offer (phase n t) u v own.1 own.2
  next t q own box := (own.1, update (phase n t) q own.1 own.2 box)
  decide _ _ own := decision own.2

variable (e : Execution n)

def wire (t : Nat) (ph : Phase n) (x : Fin n → Status) (u v : Fin n) : Option Message :=
  if emitted e.stop e.fragment t u v then offer ph u v (e.input u) (x u) else none

def step (t : Nat) (ph : Phase n) (x : Fin n → Status) (q : Fin n) : Status :=
  if live e.stop (t+1) q then
    update ph q (e.input q) (x q) (fun u => wire e t ph x u q)
  else x q

/-- Tabulate all local statuses once per boundary. Each inbox reads the
previous vector, including when several senders stop on the same transition. -/
def snapshot : Nat → Vector Status n
  | 0 => Vector.replicate n uncertain
  | t+1 =>
    let old := snapshot t
    Vector.ofFn (step e t (phase n t) old.get)

def state (t : Nat) := (snapshot e t).get

def packet (t : Nat) := wire e t (phase n t) (state e t)

@[simp] theorem state_zero (q : Fin n) : state e 0 q = uncertain := by
  simp [state, snapshot, Vector.get]

theorem state_succ (t : Nat) (q : Fin n) :
    state e (t+1) q = step e t (phase n t) (state e t) q := by
  simp [state, snapshot, Vector.get] <;> rfl

theorem run_state (t : Nat) (q : Fin n) :
    (StoppingRounds.run (program n) e t q).state = (e.input q, state e t q) := by
  induction t generalizing q with
  | zero => simp [StoppingRounds.run, program]
  | succ t ih =>
    rw [state_succ]
    cases hl : live e.stop (t+1) q <;>
      simp [StoppingRounds.run, StoppingRounds.advance, StoppingRounds.slot,
        step, wire, hl, ih] <;> rfl

theorem arrival_eq_packet (t : Nat) (u v : Fin n) :
    StoppingRounds.arrival (program n) e t u v = packet e t u v := by
  simp only [StoppingRounds.arrival, StoppingRounds.slot, run_state, packet, wire]
  rfl

theorem frozen {t : Nat} {q : Fin n} (h : live e.stop (t+1) q = false) :
    state e (t+1) q = state e t q := by simp [state_succ, step, h]

theorem decision_persistent {k l : Nat} {q : Fin n} {b : Bool}
    (h : decision (state e k q) = some b) (le : k ≤ l) :
    decision (state e l q) = some b := by
  induction le with
  | refl => exact h
  | @step l _ ih =>
    rw [state_succ]
    cases hs : state e l q <;> simp [hs, decision] at ih <;>
      simp [step, update, hs, adopt, decision, ih]

theorem live_before {k t : Nat} {q : Fin n} (le : k ≤ t) (h : live e.stop t q = true) :
    live e.stop k q = true := by
  cases hs : e.stop q <;> simp_all [live] <;> omega

theorem sender_live {t : Nat} {u v : Fin n} (gate : emitted e.stop e.fragment t u v = true) :
    live e.stop t u = true := by
  cases hs : e.stop u <;> simp_all [emitted, live] <;> omega

theorem survivor_sends {t : Nat} {u v : Fin n} (alive : live e.stop (t+1) u = true)
    (ne : u ≠ v) : emitted e.stop e.fragment t u v = true := by
  cases hs : e.stop u <;> simp_all [emitted, live] <;> omega

@[simp] theorem adopt_self (s : Status) : adopt s s = s := by cases s <;> rfl

/-- A proof classification of the entire configuration. Before a decision
there may be both uncertain and ready live participants. After an abort a
frozen ready record is possible. After a commit a frozen uncertain record
is possible. The program never reads this classification. -/
inductive Regime where
  | openVote | aborting | committing
  deriving DecidableEq

def Allows (m : Regime) (yes : Prop) (alive : Bool) : Status → Prop
  | uncertain => alive = true → m ≠ .committing
  | ready => yes ∧ (alive = true → m ≠ .aborting)
  | abort => m = .aborting
  | commit => yes ∧ m = .committing

def Fits (t : Nat) (x : Fin n → Status) (m : Regime) : Prop :=
  ∀ q, Allows m (∀ p, e.input p = true) (live e.stop t q) (x q)

theorem allows_shrink {m yes a b s} (h : Allows m yes a s) (le : b = true → a = true) :
    Allows m yes b s := by cases s <;> simp_all [Allows]

theorem allows_adopt {m yes a s v} (hs : Allows m yes a s) (hv : Allows m yes a v) :
    Allows m yes a (adopt s v) := by cases s <;> assumption

theorem fits_next {t x m} (fit : Fits e t x m) (q : Fin n) :
    Allows m (∀ p, e.input p = true) (live e.stop (t+1) q) (x q) :=
  allows_shrink (fit q) (live_before e (Nat.le_succ t))

theorem report_heard {t : Nat} {c : Fin n} {x : Fin n → Status} {s : Status}
    (hc : live e.stop (t+1) c = true) :
    heard (x c) (fun u => wire e t (.reports c) x u c) s = true →
      ∃ u, live e.stop t u = true ∧ x u = s := by
  simp only [heard, decide_eq_true_eq]
  rintro (own | ⟨u, pkt⟩)
  · exact ⟨c, live_before e (Nat.le_succ t) hc, own⟩
  · unfold wire at pkt
    split at pkt
    · rename_i gate
      simp [offer] at pkt
      exact ⟨u, sender_live e gate, pkt.2⟩
    · contradiction

theorem report_from_survivor {t : Nat} {c q : Fin n} (x : Fin n → Status)
    (hq : live e.stop (t+1) q = true) :
    heard (x c) (fun u => wire e t (.reports c) x u c) (x q) = true := by
  simp only [heard, decide_eq_true_eq]
  by_cases same : q = c
  · exact Or.inl (same ▸ rfl)
  · exact Or.inr ⟨q, by simp [wire, survivor_sends e hq same, offer, same]⟩

theorem poll_preserves {t : Nat} {c : Fin n} {x : Fin n → Status} {m : Regime}
    (fit : Fits e t x m) :
    ∃ m', Fits e (t+1) (step e t (.reports c) x) m' := by
  let box := fun u => wire e t (.reports c) x u c
  have other (q : Fin n) (ne : q ≠ c) : step e t (.reports c) x q = x q := by
    simp [step, update, ne]
  have old := fits_next e fit
  cases hc : live e.stop (t+1) c with
  | false =>
    refine ⟨m, fun q => ?_⟩
    by_cases eq : q = c
    · subst q
      simpa [step, hc] using old c
    · rw [other q eq]; exact old q
  | true =>
    have sound (s : Status) (h : heard (x c) box s = true) :
        Allows m (∀ p, e.input p = true) true s := by
      obtain ⟨u, hu, rfl⟩ := report_heard e hc h
      simpa [hu] using fit u
    have localStep : step e t (.reports c) x c = adopt (x c) (recover (x c) box) := by
      simp [step, hc, update, box]
    have sameMode (hs : Allows m (∀ p, e.input p = true) true (recover (x c) box)) :
        Fits e (t+1) (step e t (.reports c) x) m := by
      intro q
      by_cases eq : q = c
      · subst q
        rw [localStep]
        apply allows_adopt (old c)
        simpa [hc] using hs
      · rw [other q eq]; exact old q
    by_cases ha : heard (x c) box abort = true
    · exact ⟨m, sameMode (by simpa [recover, ha] using sound abort ha)⟩
    by_cases hd : heard (x c) box commit = true
    · exact ⟨m, sameMode (by simpa [recover, ha, hd] using sound commit hd)⟩
    by_cases hr : heard (x c) box ready = true
    · exact ⟨m, sameMode (by simpa [recover, ha, hd, hr] using sound ready hr)⟩
    have onlyU (q : Fin n) (hq : live e.stop (t+1) q = true) : x q = uncertain := by
      have h : heard (x c) box (x q) = true := report_from_survivor e x hq
      cases hq' : x q <;> simp_all
    have noCommit : m ≠ .committing := by
      have h := old c
      simpa [onlyU c hc, hc, Allows] using h
    refine ⟨.aborting, fun q => ?_⟩
    by_cases eq : q = c
    · subst q
      rw [localStep]
      rw [show recover (x c) box = abort by simp [recover, ha, hd, hr], onlyU c hc]
      rfl
    · rw [other q eq]
      cases hq : live e.stop (t+1) q with
      | true => simp [onlyU q hq, Allows]
      | false =>
        have h := old q
        cases hs : x q <;> simp_all [Allows]

theorem broadcast_step (t : Nat) (c : Fin n) (last : Bool) (x : Fin n → Status) (q : Fin n) :
    step e t (.broadcast c last) x q =
      (if live e.stop (t+1) q then
        if q = c then (if last = false ∧ x q = ready then commit else x q)
        else if emitted e.stop e.fragment t c q then adopt (x q) (receive (x q) (signal last (x c)))
        else x q
      else x q) := by
  by_cases eq : q = c
  · subst q
    cases hs : x c <;> cases last <;> simp [step, update, hs, adopt]
  · cases gate : emitted e.stop e.fragment t c q <;>
      simp [step, update, wire, eq, gate, offer, receive]

theorem broadcast_preserves {t : Nat} {c : Fin n} {x : Fin n → Status} {m : Regime}
    (last : Bool) (fit : Fits e t x m) :
    ∃ m', Fits e (t+1) (step e t (.broadcast c last) x) m' := by
  have old := fits_next e fit
  by_cases promotes : live e.stop (t+1) c = true ∧ last = false ∧ x c = ready
  · obtain ⟨hc, rfl, readyC⟩ := promotes
    have ⟨yes, nm⟩ : (∀ p, e.input p = true) ∧ m ≠ .aborting := by
      simpa [Allows, hc, readyC] using old c
    refine ⟨.committing, fun q => ?_⟩
    rw [broadcast_step]
    have h := old q
    cases hq : live e.stop (t+1) q with
    | false => cases hs : x q <;> simp_all [Allows]
    | true =>
      by_cases eq : q = c
      · simp [eq, readyC, Allows, yes]
      · have gate := survivor_sends e hc (Ne.symm eq)
        cases hs : x q <;> simp_all [signal, receive, adopt, Allows]
  · refine ⟨m, fun q => ?_⟩
    rw [broadcast_step]
    cases hq : live e.stop (t+1) q with
    | false => simpa [hq] using old q
    | true =>
      by_cases eq : q = c
      · subst q
        have no : ¬(last = false ∧ x c = ready) := fun h => promotes ⟨hq, h⟩
        simpa [hq, no] using old c
      · cases gate : emitted e.stop e.fragment t c q with
        | false => simpa [eq, gate, hq] using old q
        | true =>
          have src := fit c
          have dst := old q
          simp only [sender_live e gate] at src
          simp only [hq] at dst
          simp only [ite_true, eq, ite_false]
          apply allows_adopt dst
          cases hs : x c <;> cases last <;> simp_all [receive, signal]

def tally (c : Fin n) := allYes c (e.input c) (fun u => wire e 0 (.votes c) (state e 0) u c)

theorem tally_requires_yes (c : Fin n) (h : tally e c = true) : ∀ p, e.input p = true := by
  simp only [tally, allYes, Bool.and_eq_true, decide_eq_true_eq] at h
  intro p
  by_cases eq : p = c
  · exact eq ▸ h.1
  · have pkt := h.2 p eq
    unfold wire at pkt
    split at pkt
    · simpa [offer, eq] using pkt
    · contradiction

theorem votes_step (c q : Fin n) : step e 0 (.votes c) (state e 0) q =
    (if live e.stop 1 q then
      if q = c then (if tally e c then ready else abort) else if e.input q then uncertain else abort
     else uncertain) := by
  by_cases eq : q = c
  · subst q; simp [step, update, adopt, tally, wire, offer]
  · simp [step, update, eq, adopt]

theorem votes_safe (c : Fin n) : ∃ m, Fits e 1 (step e 0 (.votes c) (state e 0)) m := by
  cases ht : tally e c with
  | true =>
    have allVotes := tally_requires_yes e c ht
    refine ⟨.openVote, fun q => ?_⟩
    rw [votes_step]
    cases hl : live e.stop 1 q <;> by_cases eq : q = c <;>
      simp [ht, allVotes, eq, Allows]
  | false =>
    refine ⟨.aborting, fun q => ?_⟩
    rw [votes_step]
    cases hl : live e.stop 1 q <;> by_cases eq : q = c <;> cases hv : e.input q <;>
      simp [ht, eq, Allows]

theorem votes_time {t : Nat} {c : Fin n} (h : phase n t = .votes c) : t = 0 := by
  unfold phase at h
  repeat' split at h
  all_goals simp_all

/-- Classification by induction on physical rounds. In the only-uncertain
poll case every participant completing that round had a slot in the tally.
A ready coordinator that completes its middle round reaches every live peer. -/
theorem reachable_fits (t : Nat) : ∃ m, Fits e t (state e t) m := by
  induction t with
  | zero => exact ⟨.openVote, fun q => by simp [Allows]⟩
  | succ t ih =>
    obtain ⟨m, fit⟩ := ih
    have next : state e (t+1) = step e t (phase n t) (state e t) := funext (state_succ e t)
    rw [next]
    cases hp : phase n t with
    | votes c => cases votes_time hp; exact votes_safe e c
    | reports c => exact poll_preserves e fit
    | broadcast c last => exact broadcast_preserves e last fit
    | halt =>
      refine ⟨m, fun q => ?_⟩
      simpa [step, update] using fits_next e fit q

/-- Lemma 7.22(1), including statuses retained at stopped processes. -/
theorem ready_commit_provenance {t q} (h : state e t q = ready ∨ state e t q = commit) :
    ∀ p, e.input p = true := by
  obtain ⟨m, fit⟩ := reachable_fits e t
  have src := fit q
  rcases h with h | h <;> simp [h, Allows] at src <;> exact src.1

/-- Lemma 7.22(2). The ready exclusion applies to the live population. -/
theorem abort_excludes {t p} (h : state e t p = abort) (q : Fin n) :
    state e t q ≠ commit ∧ (live e.stop t q = true → state e t q ≠ ready) := by
  obtain ⟨m, fit⟩ := reachable_fits e t
  have hm := fit p
  have hq := fit q
  cases hs : state e t q <;> simp_all [Allows]

/-- Lemma 7.22(3). The uncertain exclusion applies to the live population. -/
theorem commit_excludes {t p} (h : state e t p = commit) (q : Fin n) :
    state e t q ≠ abort ∧ (live e.stop t q = true → state e t q ≠ uncertain) := by
  obtain ⟨m, fit⟩ := reachable_fits e t
  have hm := fit p
  have hq := fit q
  cases hs : state e t q <;> simp_all [Allows]

theorem no_vote_excludes_commit {p : Fin n} (no : e.input p = false) (t : Nat) (q : Fin n) :
    state e t q ≠ commit := by
  intro h
  have := ready_commit_provenance e (Or.inr h) p
  simp_all

/-- Uniform agreement compares decisions at arbitrary boundaries, including
records at participants which later or already stopped. -/
theorem uniform_agreement {k l : Nat} {p q : Fin n} {a b : Bool}
    (ha : decision (state e k p) = some a) (hb : decision (state e l q) = some b) : a = b := by
  have left := decision_persistent e ha (Nat.le_max_left k l)
  have right := decision_persistent e hb (Nat.le_max_right k l)
  obtain ⟨m, fit⟩ := reachable_fits e (max k l)
  have hp := fit p
  have hq := fit q
  cases hx : state e (max k l) p <;> cases hy : state e (max k l) q <;>
    simp_all [decision, Allows]

theorem phase_collect (c : Fin n) :
    phase n (3*c.val) = if c.val = 0 then .votes c else .reports c := by
  have div : 3*c.val / 3 = c.val := by omega
  have remd : 3*c.val % 3 = 0 := by omega
  simp [phase, div, remd, c.isLt, show 3*c.val = 0 ↔ c.val = 0 by omega]

theorem phase_middle (c : Fin n) : phase n (3*c.val+1) = .broadcast c false := by
  have div : (3*c.val+1) / 3 = c.val := by omega
  have remd : (3*c.val+1) % 3 = 1 := by omega
  simp [phase, div, remd, c.isLt]

theorem phase_last (c : Fin n) : phase n (3*c.val+2) = .broadcast c true := by
  have div : (3*c.val+2) / 3 = c.val := by omega
  have remd : (3*c.val+2) % 3 = 2 := by omega
  simp [phase, div, remd, c.isLt]

theorem coordinator_collected (c : Fin n) (hc : live e.stop (3*c.val+1) c = true) :
    state e (3*c.val+1) c ≠ uncertain := by
  rw [state_succ, phase_collect]
  unfold step
  simp only [hc, ite_true]
  by_cases first : c.val = 0
  · simp only [first, ite_true, update, adopt, Nat.mul_zero, state_zero]
    split <;> decide
  · simp only [first, ite_false, update, ite_true]
    cases hs : state e (3*c.val) c <;> simp only [adopt, recover] <;>
      repeat' split
    all_goals decide

theorem middle_coordinator (c : Fin n) (hc : live e.stop (3*c.val+2) c = true) :
    state e (3*c.val+2) c =
      (if state e (3*c.val+1) c = ready then commit else state e (3*c.val+1) c) := by
  rw [state_succ, phase_middle, broadcast_step]
  simp [hc]

theorem broadcast_peer {t : Nat} {c q : Fin n} {last : Bool}
    (ph : phase n t = .broadcast c last) (ne : q ≠ c)
    (hc : live e.stop (t+1) c = true) (hq : live e.stop (t+1) q = true) :
    state e (t+1) q = adopt (state e t q) (receive (state e t q) (signal last (state e t c))) := by
  rw [state_succ, ph, broadcast_step]
  simp [ne, hq, survivor_sends e hc (Ne.symm ne)]

theorem decision_of_adopt {x y : Status} (h : decision y ≠ none) :
    ∃ b, decision (adopt x y) = some b := by
  cases x <;> cases y <;> simp_all [adopt, decision]

/-- A successful rotation. A coordinator in abort reaches peers in the
middle round. A coordinator in ready commits and reaches peers in the last
round. A coordinator already in commit repeats its decision. -/
theorem completed_triple (c q : Fin n)
    (hc : live e.stop (3*c.val+3) c = true) (hq : live e.stop (3*c.val+3) q = true) :
    ∃ b, decision (state e (3*c.val+3) q) = some b := by
  have hc₂ := live_before e (show 3*c.val+2 ≤ 3*c.val+3 by omega) hc
  have hq₂ := live_before e (show 3*c.val+2 ≤ 3*c.val+3 by omega) hq
  have gathered := coordinator_collected e c (live_before e (by omega) hc)
  have mid := middle_coordinator e c hc₂
  have after (b : Bool) (h : decision (state e (3*c.val+2) q) = some b) :
      ∃ b, decision (state e (3*c.val+3) q) = some b :=
    ⟨b, decision_persistent e h (by omega)⟩
  by_cases eq : q = c
  · subst q
    cases hs : state e (3*c.val+1) c <;> simp_all [decision]
    all_goals apply after _ <;> simp [mid, decision]
  · have middle := broadcast_peer e (phase_middle c) eq hc₂ hq₂
    have last := broadcast_peer e (phase_last c) eq hc hq
    cases hs : state e (3*c.val+1) c with
    | uncertain => contradiction
    | abort =>
      rw [hs] at middle
      obtain ⟨b, hb⟩ := decision_of_adopt (x := state e (3*c.val+1) q) (y := abort) (by decide)
      exact after b (middle ▸ hb)
    | ready | commit =>
      simp [hs] at mid
      rw [last, mid]
      exact decision_of_adopt (y := commit) (by decide)

/-- Lemma 7.23, allowing failures of any of the other participants. -/
theorem first_triple_termination (c q : Fin n) (first : c.val = 0)
    (hc : live e.stop 3 c = true) (hq : live e.stop 3 q = true) :
    ∃ b, decision (state e 3 q) = some b := by
  simpa [first] using completed_triple e c q (by simpa [first] using hc) (by simpa [first] using hq)

/-- Each survivor completes at least its own scheduled triple. -/
theorem strong_termination (q : Fin n) (survives : e.stop q = none) :
    ∃ b, decision (state e (3*n) q) = some b := by
  have liveQ : live e.stop (3*q.val+3) q = true := by simp [live, survives]
  obtain ⟨b, hb⟩ := completed_triple e q q liveQ liveQ
  exact ⟨b, decision_persistent e hb (by have := q.isLt; omega)⟩

theorem clean_tally (c : Fin n) (clean : ∀ p, e.stop p = none) :
    tally e c = decide (∀ p, e.input p = true) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  refine ⟨tally_requires_yes e c, fun yes => ?_⟩
  simp only [tally, allYes, yes, Bool.true_and, decide_eq_true_eq]
  intro u ne
  simp [wire, emitted, clean, ne, offer, yes]

theorem failure_free_decision (clean : ∀ p, e.stop p = none) (q : Fin n) :
    decision (state e 3 q) = some (decide (∀ p, e.input p = true)) := by
  let c : Fin n := ⟨0, Nat.zero_lt_of_lt q.isLt⟩
  have first : c.val = 0 := rfl
  have hc t : live e.stop t c = true := by simp [live, clean]
  have ph : phase n 0 = .votes c := by simpa [first] using phase_collect c
  have one : state e 1 c = if tally e c then ready else abort := by
    rw [state_succ, ph, votes_step]
    simp [hc]
  have two := middle_coordinator e c (hc _)
  simp only [first, Nat.mul_zero, Nat.zero_add, one] at two
  have own : decision (state e 2 c) = some (tally e c) := by
    rw [two]; cases tally e c <;> rfl
  obtain ⟨b, hb⟩ := first_triple_termination e c q first (hc 3) (by simp [live, clean])
  rw [hb, uniform_agreement e hb own, clean_tally e c clean]

/-- Theorem 7.24 for the base protocol. Safety includes frozen decisions.
Termination quantifies over each permanent survivor independently. -/
theorem theorem_7_24 :
    (∀ k l p q a b, decision (state e k p) = some a → decision (state e l q) = some b → a = b) ∧
    (∀ p, e.input p = false → ∀ t q, state e t q ≠ commit) ∧
    ((∀ p, e.stop p = none) → ∀ q, decision (state e 3 q) = some (decide (∀ p, e.input p = true))) ∧
    (∀ q, e.stop q = none → ∃ b, decision (state e (3*n) q) = some b) :=
  ⟨fun _ _ _ _ _ _ => uniform_agreement e, fun _ => no_vote_excludes_commit e,
   failure_free_decision e, strong_termination e⟩

/-! ## Physical messages and deadlines -/

/-- Each occupied directed port counts once, even if its receiver has stopped. -/
def countWires (w : Fin n → Fin n → Option Message) :=
  ((List.finRange n).map fun u => ((List.finRange n).map fun v => (w u v).isSome.toNat).sum).sum

def roundMessages (t : Nat) := countWires (packet e t)

def messages : Nat → Nat
  | 0 => 0
  | t+1 => messages t + roundMessages e t

theorem round_accounting (t : Nat) :
    roundMessages e t = countWires (StoppingRounds.arrival (program n) e t) := by
  simp only [roundMessages, funext (fun u => funext (arrival_eq_packet e t u))]

def runMessages : Nat → Nat
  | 0 => 0
  | t+1 => runMessages t + countWires (StoppingRounds.arrival (program n) e t)

theorem cumulative_accounting (t : Nat) : messages e t = runMessages e t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [messages, runMessages, ih, round_accounting]

theorem collect_count {t : Nat} {c : Fin n} (h : phase n t = .votes c ∨ phase n t = .reports c) :
    roundMessages e t = (List.finRange n).countP (fun u => (packet e t u c).isSome) := by
  unfold roundMessages countWires
  have row (u : Fin n) := TwoPhaseCommit.sum_single_port c (fun v => (packet e t u v).isSome.toNat)
    (fun v ne => by rcases h with h | h <;> simp [packet, wire, h, offer, ne])
  simp only [row]
  apply TwoPhaseCommit.sum_occupied

theorem broadcast_count {t : Nat} {c : Fin n} {last : Bool} (h : phase n t = .broadcast c last) :
    roundMessages e t = (List.finRange n).countP (fun v => (packet e t c v).isSome) := by
  unfold roundMessages countWires
  rw [TwoPhaseCommit.sum_single_port c]
  · apply TwoPhaseCommit.sum_occupied
  · intro u ne
    simp [packet, wire, h, offer, ne, List.map_const', List.sum_replicate_nat]

theorem phase_halt {t : Nat} (h : 3*n ≤ t) : phase n t = .halt := by
  simp [phase, show ¬t/3 < n by omega]

theorem packet_silent {t : Nat} (h : 3*n ≤ t) (u v : Fin n) : packet e t u v = none := by
  simp [packet, wire, phase_halt h, offer]

theorem halt_count {t : Nat} (h : phase n t = .halt) : roundMessages e t = 0 := by
  simp [roundMessages, countWires, packet, wire, h, offer, List.map_const', List.sum_replicate_nat]

theorem self_silent (t : Nat) (q : Fin n) : packet e t q q = none := by
  simp [packet, wire, StoppingConsensus.no_self_send]

theorem roundMessages_bound (t : Nat) : roundMessages e t ≤ n-1 := by
  cases h : phase n t with
  | halt => simp [halt_count e h]
  | votes c | reports c | broadcast c last =>
    first | rw [collect_count e (Or.inl h)] | rw [collect_count e (Or.inr h)] | rw [broadcast_count e h]
    rw [← TwoPhaseCommit.count_peers c]
    apply List.countP_mono_left
    intro q _ hq
    by_cases eq : q = c <;> simp_all [self_silent]

theorem prefix_bound (t : Nat) : messages e t ≤ t*(n-1) := by
  induction t with
  | zero => simp [messages]
  | succ t ih => rw [messages, Nat.succ_mul]; exact Nat.add_le_add ih (roundMessages_bound e t)

theorem first_deadline_messages : messages e 3 ≤ 3*(n-1) := prefix_bound e 3

theorem after_halt (k : Nat) : messages e (3*n+k) = messages e (3*n) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.add_succ, messages, halt_count e (phase_halt (by omega)), Nat.add_zero, ih]

theorem messages_bound (t : Nat) : messages e t ≤ 3*n*(n-1) := by
  by_cases ht : t ≤ 3*n
  · exact Nat.le_trans (prefix_bound e t) (Nat.mul_le_mul_right _ ht)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 3*n ≤ t)
    rw [after_halt]; exact prefix_bound e _

/-- With reliable delivery all peers send their vote or status, including
peers that already decided. -/
theorem clean_collect_count (clean : ∀ p, e.stop p = none) {t c}
    (ph : phase n t = .votes c ∨ phase n t = .reports c) :
    roundMessages e t = n-1 := by
  rw [collect_count e ph, ← TwoPhaseCommit.count_peers c]
  congr 1
  funext u
  rcases ph with h | h <;> by_cases eq : u = c <;> simp [packet, wire, h, offer, emitted, clean, eq]

theorem clean_broadcast_count (clean : ∀ p, e.stop p = none) {t c last}
    (ph : phase n t = .broadcast c last) :
    roundMessages e t = if (signal last (state e t c)).isSome then n-1 else 0 := by
  rw [broadcast_count e ph]
  have slots (v : Fin n) : (packet e t c v).isSome =
      (v != c && (signal last (state e t c)).isSome) := by
    by_cases eq : v = c <;> simp [packet, wire, ph, offer, emitted, clean, eq, Ne.symm]
  cases hs : (signal last (state e t c)).isSome <;> simp [slots, hs, TwoPhaseCommit.count_peers]

/-- The initial coordinator enters ready or abort. Later clean coordinators
already have the common decision when their own poll completes. -/
theorem clean_collected (clean : ∀ p, e.stop p = none) (c : Fin n) :
    state e (3*c.val+1) c =
      if decide (∀ p, e.input p = true) then (if c.val = 0 then ready else commit) else abort := by
  by_cases first : c.val = 0
  · have ph : phase n 0 = .votes c := by simpa [first] using phase_collect c
    simp only [first, Nat.mul_zero, Nat.zero_add, ite_true]
    rw [state_succ, ph, votes_step, clean_tally e c clean]
    simp [live, clean]
  · have h := decision_persistent e (failure_free_decision e clean c) (show 3 ≤ 3*c.val+1 by omega)
    cases hs : state e (3*c.val+1) c <;> cases hv : decide (∀ p, e.input p = true) <;>
      simp_all [decision]

/-- Clean abort uses two stars per triple. Clean commit uses three. -/
theorem clean_triple_messages (clean : ∀ p, e.stop p = none) (c : Fin n) :
    messages e (3*c.val+3) = messages e (3*c.val) +
      (if decide (∀ p, e.input p = true) then 3 else 2)*(n-1) := by
  have collect := phase_collect c
  have poll : phase n (3*c.val) = .votes c ∨ phase n (3*c.val) = .reports c := by
    rw [collect]; split <;> simp
  have mid := middle_coordinator e c (by simp [live, clean])
  rw [clean_collected e clean c] at mid
  rw [messages, messages, messages, clean_collect_count e clean poll,
    clean_broadcast_count e clean (phase_middle c), clean_broadcast_count e clean (phase_last c),
    mid, clean_collected e clean c]
  cases hv : decide (∀ p, e.input p = true) <;> by_cases first : c.val = 0 <;>
    simp [first, signal] <;> omega

theorem failure_free_first_messages (clean : ∀ p, e.stop p = none) (hn : 0 < n) :
    messages e 3 = (if decide (∀ p, e.input p = true) then 3 else 2)*(n-1) := by
  simpa [messages] using clean_triple_messages e clean (⟨0, hn⟩ : Fin n)

theorem failure_free_total_messages (clean : ∀ p, e.stop p = none) :
    messages e (3*n) = n*((if decide (∀ p, e.input p = true) then 3 else 2)*(n-1)) := by
  have prefixCost (k : Nat) (le : k ≤ n) :
      messages e (3*k) = k*((if decide (∀ p, e.input p = true) then 3 else 2)*(n-1)) := by
    induction k with
    | zero => simp [messages]
    | succ k ih =>
      have hc := clean_triple_messages e clean (⟨k, by omega⟩ : Fin n)
      rw [Nat.mul_succ, Nat.succ_mul k, ← ih (by omega)]
      exact hc
  exact prefixCost n (Nat.le_refl _)

end DistributedAlgorithms.ThreePhaseCommit
