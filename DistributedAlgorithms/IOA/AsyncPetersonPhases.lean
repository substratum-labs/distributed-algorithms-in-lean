import DistributedAlgorithms.IOA.AsyncPetersonHistory
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card

/-! Finite local evaluation blocks for constructing Peterson stream certificates. -/
namespace DistributedAlgorithms.AsyncPeterson

/-- The local comparison machine, with no sends removed from its produced list. -/
inductive ControlRun : Local → List Control → Local → Prop
  | nil (s : Local) : ControlRun s [] s
  | cons {s t u : Local} {action : Control} {later : List Control} :
      perform s action = some t → ControlRun t later u → ControlRun s (action :: later) u

theorem ControlRun.append {s t u : Local} {a b : List Control}
    (first : ControlRun s a t) (second : ControlRun t b u) : ControlRun s (a ++ b) u := by
  induction first with
  | nil => exact second
  | cons move _ prior => exact .cons move (prior second)

def withMoreInput (s : Local) (extra : List Nat) : Local :=
  {s with incoming := s.incoming ++ extra}

private theorem perform_withMoreInput {s t : Local} {action : Control}
    (move : perform s action = some t) (extra : List Nat) :
    perform (withMoreInput s extra) action = some (withMoreInput t extra) := by
  cases action <;> cases stage : s.stage <;> cases inbox : s.incoming <;>
    simp [perform,stage,inbox] at move
  all_goals
    first | (subst t; simp [perform,withMoreInput,stage,inbox]) |
      (obtain ⟨condition,rfl⟩ := move; simp [perform,withMoreInput,stage,inbox,condition])

/-- Appending new input preserves every step of an already legal local run. -/
theorem ControlRun.withMoreInput {s t : Local} {trace : List Control}
    (run : ControlRun s trace t) (extra : List Nat) :
    ControlRun (withMoreInput s extra) trace (withMoreInput t extra) := by
  induction run with
  | nil => exact .nil _
  | cons move _ prior => exact .cons (perform_withMoreInput move extra) prior

private theorem referenceFrame_succ_of_control {s : Local} {own : Nat} {input : List Nat}
    {k : Nat} {action : Control} (move : perform (referenceFrame own input k) action = some s) :
    referenceFrame own input (k+1) = s := by
  have equal := (local_replay (sent := []) (future := [])
    (s := referenceFrame own input k) (reference := referenceFrame own input k)
    ⟨rfl,rfl,by simp,Iff.rfl⟩ move).1
  simp [referenceFrame,← equal,move]

/-- A witnessed local run from a reference frame is exactly the evaluation
of the corresponding number of internal actions. -/
theorem ControlRun.reference_replay {own : Nat} {input : List Nat} {k : Nat}
    {trace : List Control} {t : Local} (run : ControlRun (referenceFrame own input k) trace t) :
    referenceFrame own input (k+trace.length) = t := by
  generalize start : referenceFrame own input k = s at run
  induction run generalizing k with
  | nil q => simpa using start
  | @cons s t u action later move rest ih =>
    rw [← start] at move
    have next := referenceFrame_succ_of_control move
    simp only [List.length_cons]
    rw [show k+(later.length+1) = (k+1)+later.length by omega]
    exact ih next

/-- Given the two FIFO heads of an active phase, three local actions either
adopt and enqueue the middle candidate or enter permanent relay mode. -/
theorem active_phase_block {s : Local} {own middle other : Nat} {remaining : List Nat}
    (phase : s.stage = .first own) (input : s.incoming = middle :: other :: remaining) :
    ∃ t, ControlRun s [.first,.second,
        if max own other < middle then .advance else .retire] t ∧
      t.incoming = remaining ∧
      t.status = (if middle = own ∧ s.status = .searching then .chosen else s.status) ∧
      (if max own other < middle then
        t.stage = .first middle ∧ t.outgoing = s.outgoing ++ [middle,middle]
        else t.stage = .relay ∧ t.outgoing = s.outgoing ++ [middle]) := by
  let first : Local := {s with
    stage := .second own middle
    status := if middle = own ∧ s.status = .searching then .chosen else s.status
    incoming := other :: remaining
    outgoing := s.outgoing ++ [middle]}
  let second : Local := {first with stage := .compare own middle other, incoming := remaining}
  have hfirst : perform s .first = some first := by simp [perform,phase,input,first]
  have hsecond : perform first .second = some second := rfl
  by_cases test : max own other < middle
  · let t : Local := {second with stage := .first middle, outgoing := second.outgoing ++ [middle]}
    have third : perform second .advance = some t := by simp [perform,second,first,test,t]
    refine ⟨t, ?_,rfl,rfl,?_⟩
    · simp only [test,ite_true]
      exact .cons hfirst (.cons hsecond (.cons third (.nil _)))
    · simp [test,t,second,first,List.append_assoc]
  · let t : Local := {second with stage := .relay}
    have third : perform second .retire = some t := by
      simp [perform,second,first,Nat.le_of_not_gt test,t]
    refine ⟨t, ?_,rfl,rfl,?_⟩
    · simp only [test,ite_false]
      exact .cons hfirst (.cons hsecond (.cons third (.nil _)))
    · simp [test,t,second,first]

/-- A relay copies a full pair of adjacent phase inputs without changing
their order or the rest of the incoming queue. -/
theorem relay_phase_block {s : Local} {a b : Nat} {remaining : List Nat}
    (mode : s.stage = .relay) (input : s.incoming = a :: b :: remaining) :
    ∃ t, ControlRun s [.relay,.relay] t ∧ t.stage = .relay ∧
      t.incoming = remaining ∧ t.status = s.status ∧ t.outgoing = s.outgoing ++ [a,b] := by
  let first : Local := {s with incoming := b :: remaining, outgoing := s.outgoing ++ [a]}
  let second : Local := {first with incoming := remaining, outgoing := first.outgoing ++ [b]}
  have hfirst : perform s .relay = some first := by simp [perform,mode,input,first]
  have hsecond : perform first .relay = some second := by simp [perform,first,second,mode]
  exact ⟨second,.cons hfirst (.cons hsecond (.nil _)),mode,rfl,rfl,by
    simp [second,first,List.append_assoc]⟩

section CyclicBlocks

open DistributedAlgorithms.Ring

variable {n : Nat} [NeZero n]

/-- The two clockwise passages of one phase on the physical ring.
An active endpoint emits its own candidate on the first passage and forwards
the first value it read on the second. A relay forwards both passages. -/
structure PhaseLayout (n : Nat) [NeZero n] where
  active : Fin n → Option Nat
  first : Fin n → Nat
  second : Fin n → Nat
  firstActive : ∀ i own, active i = some own → first i = own
  secondActive : ∀ i own, active i = some own → second i = first (prev i)
  firstRelay : ∀ i, active i = none → first i = first (prev i)
  secondRelay : ∀ i, active i = none → second i = second (prev i)

def PhaseLayout.next (phase : PhaseLayout n) (i : Fin n) : Option Nat :=
  (phase.active i).bind fun own =>
    let middle := phase.first (prev i)
    let other := phase.second (prev i)
    if max own other < middle then some middle else none

def PhaseLayout.linkBlock (phase : PhaseLayout n) (i : Fin n) : List Nat :=
  [phase.first i, phase.second i]

def phaseMode (candidate : Option Nat) : Stage :=
  match candidate with
  | none => .relay
  | some value => .first value

/-- Local state at a phase boundary. An active process has already queued
its next candidate while a relay has only its previous outputs. -/
structure AtPhaseBoundary (candidate : Option Nat) (past : List Nat) (s : Local) : Prop where
  mode : s.stage = phaseMode candidate
  incoming : s.incoming = []
  outgoing : s.outgoing = past ++ candidate.toList

/-- A selecting first read matches the process's current candidate. -/
def PhaseLayout.matchesAt (phase : PhaseLayout n) (i : Fin n) : Prop :=
  phase.active i = some (phase.first (prev i))

theorem evaluate_phase_block (phase : PhaseLayout n) (i : Fin n) {s : Local} {past : List Nat}
    (start : AtPhaseBoundary (phase.active i) past s) :
    ∃ trace t,
      ControlRun (withMoreInput s (phase.linkBlock (prev i))) trace t ∧
      AtPhaseBoundary (phase.next i) (past ++ phase.linkBlock i) t ∧
      (t.status = .searching ↔ s.status = .searching ∧ ¬ phase.matchesAt i) := by
  cases active : phase.active i with
  | none =>
    have mode : (withMoreInput s (phase.linkBlock (prev i))).stage = .relay := by
      simpa [withMoreInput,active,phaseMode] using start.mode
    have input : (withMoreInput s (phase.linkBlock (prev i))).incoming =
        phase.first (prev i) :: phase.second (prev i) :: [] := by
      simp [withMoreInput,start.incoming,PhaseLayout.linkBlock]
    obtain ⟨t,ready,relay,outbox,status,produced⟩ := relay_phase_block mode input
    refine ⟨_,t,ready,⟨?_,outbox,?_⟩,?_⟩
    · simpa [PhaseLayout.next,phaseMode,active] using relay
    · simpa [withMoreInput,start.outgoing,active,PhaseLayout.next,PhaseLayout.linkBlock,
        phase.firstRelay i active,phase.secondRelay i active] using produced
    · simp [status,withMoreInput,PhaseLayout.matchesAt,active]
  | some own =>
    have mode : (withMoreInput s (phase.linkBlock (prev i))).stage = .first own := by
      simpa [withMoreInput,active,phaseMode] using start.mode
    have input : (withMoreInput s (phase.linkBlock (prev i))).incoming =
        phase.first (prev i) :: phase.second (prev i) :: [] := by
      simp [withMoreInput,start.incoming,PhaseLayout.linkBlock]
    obtain ⟨t,ready,inbox,status,decision⟩ := active_phase_block mode input
    have searching : t.status = .searching ↔ s.status = .searching ∧ ¬ phase.matchesAt i := by
      by_cases sameValue : phase.first (prev i) = own
      · by_cases prior : s.status = .searching <;>
          simp [status,withMoreInput,PhaseLayout.matchesAt,active,sameValue,prior]
      · simp [status,withMoreInput,PhaseLayout.matchesAt,active,sameValue,Ne.symm sameValue]
    refine ⟨_,t,ready,?_,searching⟩
    by_cases keeps : max own (phase.second (prev i)) < phase.first (prev i)
    · rw [ite_eq_left keeps] at decision
      have next : phase.next i = some (phase.first (prev i)) := by
        simp only [PhaseLayout.next,active,Option.bind_some,keeps,ite_true]
      constructor
      · simpa [next,phaseMode] using decision.1
      · exact inbox
      · simpa [withMoreInput,start.outgoing,active,next,PhaseLayout.linkBlock,
          phase.firstActive i own active,phase.secondActive i own active,
          List.append_assoc] using decision.2
    · rw [ite_eq_right keeps] at decision
      have next : phase.next i = none := by
        simp only [PhaseLayout.next,active,Option.bind_some,keeps,ite_false]
      constructor
      · simpa [next,phaseMode] using decision.1
      · exact inbox
      · simpa [withMoreInput,start.outgoing,active,next,PhaseLayout.linkBlock,
          phase.firstActive i own active,phase.secondActive i own active,
          List.append_assoc] using decision.2

private def leftward (i : Fin n) (d : Nat) : Fin n :=
  advance i (n-d)

private theorem leftward_zero (i : Fin n) : leftward i 0 = i := by
  simp [leftward]

private theorem leftward_succ (i : Fin n) {d : Nat} (proper : d < n) :
    leftward i (d+1) = leftward (prev i) d := by
  unfold leftward prev
  rw [advance_add,show n-1+(n-d) = (n-(d+1))+n by omega,← advance_add,advance_lap]

private theorem leftward_reaches (i j : Fin n) : ∃ d < n, leftward i d = j := by
  by_cases same : j = i
  · subst j
    exact ⟨0,Nat.pos_of_ne_zero (NeZero.ne n),leftward_zero i⟩
  obtain ⟨d,pos,proper,reach⟩ := reaches_before_lap i j same
  exact ⟨n-d,by omega,by simpa [leftward,show n-(n-d) = d by omega] using reach⟩

private theorem exists_active_distance (active : Fin n → Option Nat)
    (nonempty : ∃ i, active i ≠ none) (i : Fin n) :
    ∃ d, d < n ∧ active (leftward i d) ≠ none := by
  obtain ⟨j,yes⟩ := nonempty
  obtain ⟨d,proper,reached⟩ := leftward_reaches i j
  exact ⟨d,proper,reached ▸ yes⟩

noncomputable def activeDistance (active : Fin n → Option Nat)
    (nonempty : ∃ i, active i ≠ none) (i : Fin n) : Nat := by
  classical
  exact Nat.find (exists_active_distance active nonempty i)

noncomputable def activeSource (active : Fin n → Option Nat)
    (nonempty : ∃ i, active i ≠ none) (i : Fin n) : Fin n :=
  leftward i (activeDistance active nonempty i)

private theorem distance_spec {active : Fin n → Option Nat}
    (nonempty : ∃ i, active i ≠ none) (i : Fin n) :
    activeDistance active nonempty i < n ∧ active (activeSource active nonempty i) ≠ none := by
  classical
  exact Nat.find_spec (exists_active_distance active nonempty i)

private theorem distance_min {active : Fin n → Option Nat}
    (nonempty : ∃ i, active i ≠ none) {i : Fin n} {d : Nat} (proper : d < n)
    (hit : active (leftward i d) ≠ none) : activeDistance active nonempty i ≤ d := by
  classical
  exact Nat.find_min' (exists_active_distance active nonempty i) ⟨proper,hit⟩

theorem source_of_active {active : Fin n → Option Nat}
    (nonempty : ∃ i, active i ≠ none) {i : Fin n} (here : active i ≠ none) :
    activeSource active nonempty i = i := by
  have zero := distance_min nonempty (i := i) (d := 0) (Nat.pos_of_ne_zero (NeZero.ne n))
    (by simpa [leftward_zero] using here)
  unfold activeSource
  rw [Nat.eq_zero_of_le_zero zero,leftward_zero]

theorem activeDistance_relay {active : Fin n → Option Nat}
    (nonempty : ∃ i, active i ≠ none) {i : Fin n} (relay : active i = none) :
    activeDistance active nonempty i = activeDistance active nonempty (prev i) + 1 := by
  let d := activeDistance active nonempty i
  let p := activeDistance active nonempty (prev i)
  have proper : d < n := (distance_spec nonempty i).1
  have source : active (leftward i d) ≠ none := (distance_spec nonempty i).2
  have positive : 0 < d := by
    by_contra! none
    have zero : d = 0 := by omega
    rw [zero,leftward_zero,relay] at source
    contradiction
  have backward : leftward i d = leftward (prev i) (d-1) := by
    rw [show d = (d-1)+1 by omega]
    exact leftward_succ i (by omega)
  have before : p ≤ d-1 :=
    distance_min nonempty (i := prev i) (by omega) (backward ▸ source)
  have predSource : active (leftward (prev i) p) ≠ none := (distance_spec nonempty (prev i)).2
  have current : d ≤ p+1 := by
    apply distance_min nonempty (i := i) (by omega)
    rwa [leftward_succ i (by omega)]
  change d = p+1
  omega

theorem source_of_relay {active : Fin n → Option Nat}
    (nonempty : ∃ i, active i ≠ none) {i : Fin n} (relay : active i = none) :
    activeSource active nonempty i = activeSource active nonempty (prev i) := by
  unfold activeSource
  rw [activeDistance_relay nonempty relay,leftward_succ i (distance_spec nonempty (prev i)).1]

/-- Trace both passages back to the nearest active process. This constructs
the two coherent FIFO words of a phase from any nonempty active set. -/
noncomputable def layoutOfActive (active : Fin n → Option Nat)
    (nonempty : ∃ i, active i ≠ none) : PhaseLayout n where
  active := active
  first i := (active (activeSource active nonempty i)).getD 0
  second i := (active (activeSource active nonempty (prev (activeSource active nonempty i)))).getD 0
  firstActive i own here := by
    rw [source_of_active nonempty (i := i) (by simp [here]),here]
    rfl
  secondActive i own here := by
    rw [source_of_active nonempty (i := i) (by simp [here])]
  firstRelay i relay := by rw [source_of_relay nonempty relay]
  secondRelay i relay := by rw [source_of_relay nonempty relay]

/-- The nearest active predecessor is strictly before the starting node,
and wraps to it only if no other active position intervenes. -/
noncomputable def previousActive (active : Fin n → Option Nat)
    (nonempty : ∃ i, active i ≠ none) (i : Fin n) : Fin n :=
  activeSource active nonempty (prev i)

noncomputable def previousDistance (active : Fin n → Option Nat)
    (nonempty : ∃ i, active i ≠ none) (i : Fin n) : Nat :=
  activeDistance active nonempty (prev i)+1

theorem previous_active {active : Fin n → Option Nat} (nonempty : ∃ i, active i ≠ none)
    (i : Fin n) : active (previousActive active nonempty i) ≠ none :=
  (distance_spec nonempty (prev i)).2

private theorem previous_geometry {active : Fin n → Option Nat}
    (nonempty : ∃ i, active i ≠ none) (i : Fin n) :
    0 < previousDistance active nonempty i ∧ previousDistance active nonempty i ≤ n ∧
    advance (previousActive active nonempty i) (previousDistance active nonempty i) = i := by
  let d := activeDistance active nonempty (prev i)
  have proper : d < n := (distance_spec nonempty (prev i)).1
  refine ⟨Nat.succ_pos _,by unfold previousDistance; omega,?_⟩
  change advance (leftward (prev i) d) (d+1) = i
  rw [← leftward_succ i proper]
  unfold leftward
  rw [advance_add,show n-(d+1)+(d+1) = n by omega,advance_lap]

private theorem previous_interior_relay {active : Fin n → Option Nat}
    (nonempty : ∃ i, active i ≠ none) {i : Fin n} {d : Nat}
    (pos : 0 < d) (interior : d < previousDistance active nonempty i) :
    active (leftward i d) = none := by
  by_contra notRelay
  let chosen := activeDistance active nonempty (prev i)
  have limit : chosen < n := (distance_spec nonempty (prev i)).1
  have interior' : d < chosen+1 := interior
  have step : leftward i d = leftward (prev i) (d-1) := by
    rw [show d = (d-1)+1 by omega]
    exact leftward_succ i (by omega)
  have shortest := distance_min nonempty (i := prev i) (d := d-1) (by omega) (step ▸ notRelay)
  change chosen ≤ d-1 at shortest
  omega

/-- Distinct active receivers have different active predecessors. -/
theorem previous_active_injective {active : Fin n → Option Nat}
    (nonempty : ∃ i, active i ≠ none) {i j : Fin n}
    (hi : active i ≠ none) (hj : active j ≠ none)
    (same : previousActive active nonempty i = previousActive active nonempty j) : i = j := by
  let a := previousDistance active nonempty i
  let b := previousDistance active nonempty j
  have ⟨aPos,aLimit,aPath⟩ := previous_geometry nonempty i
  have ⟨bPos,bLimit,bPath⟩ := previous_geometry nonempty j
  change 0 < a at aPos
  change 0 < b at bPos
  change a ≤ n at aLimit
  change b ≤ n at bLimit
  change advance (previousActive active nonempty i) a = i at aPath
  change advance (previousActive active nonempty j) b = j at bPath
  rw [← same] at bPath
  have impossible {x y p : Fin n} {c d : Nat} (less : c < d)
      (pos : 0 < c) (bound : d ≤ n)
      (reachX : advance p c = x) (reachY : advance p d = y)
      (dist : d = previousDistance active nonempty y) (activeX : active x ≠ none) : False := by
    have behind : leftward y (d-c) = x := by
      unfold leftward
      rw [← reachY,advance_add,show d+(n-(d-c)) = c+n by omega,← advance_add,advance_lap,reachX]
    have wouldRelay := previous_interior_relay nonempty (i := y) (d := d-c) (by omega)
      (by rw [← dist]; omega)
    exact activeX (behind ▸ wouldRelay)
  rcases Nat.lt_trichotomy a b with lt | eq | gt
  · exact (impossible lt aPos bLimit aPath bPath rfl hi).elim
  · exact aPath.symm.trans (eq ▸ bPath)
  · exact (impossible gt bPos aLimit bPath aPath rfl hj).elim

/-- With another active position on the ring, the active predecessor is
a different process. -/
theorem previous_active_ne {active : Fin n → Option Nat}
    (nonempty : ∃ i, active i ≠ none) {i j : Fin n} (different : j ≠ i)
    (other : active j ≠ none) : previousActive active nonempty i ≠ i := by
  intro fixed
  obtain ⟨pos,limit,path⟩ := previous_geometry nonempty i
  let d := previousDistance active nonempty i
  change 0 < d at pos
  change d ≤ n at limit
  change advance (previousActive active nonempty i) d = i at path
  rw [fixed] at path
  have lap : d = n := by
    by_contra no
    exact (before_lap_ne i pos (by omega)) path
  obtain ⟨offset,within,reached⟩ := leftward_reaches i j
  have nonzero : 0 < offset := by
    by_contra! zero
    have eq : offset = 0 := by omega
    rw [eq,leftward_zero] at reached
    exact different reached.symm
  have relay := previous_interior_relay nonempty (i := i) (d := offset) nonzero
    (by change offset < d; omega)
  exact other (reached ▸ relay)

private def candidateValue (active : Fin n → Option Nat) (i : Fin n) : Nat :=
  (active i).getD 0

def distinctCandidates (active : Fin n → Option Nat) : Prop :=
  ∀ {i j}, active i ≠ none → active j ≠ none →
    candidateValue active i = candidateValue active j → i = j

def activePositions (active : Fin n → Option Nat) : Finset (Fin n) :=
  Finset.univ.filter fun i => (active i).isSome

omit [NeZero n] in
private theorem mem_active {active : Fin n → Option Nat} {i : Fin n} :
    i ∈ activePositions active ↔ active i ≠ none := by
  unfold activePositions
  cases h : active i <;> simp [h]

private theorem comparison_formula {active : Fin n → Option Nat}
    (nonempty : ∃ i, active i ≠ none) {i : Fin n} (here : active i ≠ none) :
    (layoutOfActive active nonempty).next i =
      if max (candidateValue active i)
          (candidateValue active (previousActive active nonempty (previousActive active nonempty i))) <
          candidateValue active (previousActive active nonempty i)
      then some (candidateValue active (previousActive active nonempty i)) else none := by
  cases h : active i with
  | none => exact (here h).elim
  | some c =>
    simp only [PhaseLayout.next,layoutOfActive,h,Option.bind_some,candidateValue,
      previousActive,Option.getD_some]
    rfl

private theorem next_adoption {active : Fin n → Option Nat} (nonempty : ∃ i, active i ≠ none)
    {i : Fin n} (selected : (layoutOfActive active nonempty).next i ≠ none) :
    active i ≠ none ∧
    (layoutOfActive active nonempty).next i = some (candidateValue active (previousActive active nonempty i)) ∧
    candidateValue active i < candidateValue active (previousActive active nonempty i) ∧
    candidateValue active (previousActive active nonempty (previousActive active nonempty i)) <
      candidateValue active (previousActive active nonempty i) := by
  have here : active i ≠ none := by
    intro inactive
    apply selected
    simp [PhaseLayout.next,layoutOfActive,inactive]
  have form := comparison_formula nonempty here
  rw [form] at selected
  split at selected
  · rename_i wins
    exact ⟨here,by simpa only [wins,ite_true] using form,
      (max_lt_iff.mp wins).1,(max_lt_iff.mp wins).2⟩
  · contradiction

theorem next_distinct {active : Fin n → Option Nat} (nonempty : ∃ i, active i ≠ none)
    (unique : distinctCandidates active) : distinctCandidates (layoutOfActive active nonempty).next := by
  intro i j ih jh eq
  obtain ⟨hereI,toI,_,_⟩ := next_adoption nonempty ih
  obtain ⟨hereJ,toJ,_,_⟩ := next_adoption nonempty jh
  have moved : candidateValue active (previousActive active nonempty i) =
      candidateValue active (previousActive active nonempty j) := by simpa [candidateValue,toI,toJ] using eq
  exact previous_active_injective nonempty hereI hereJ
    (unique (previous_active nonempty i) (previous_active nonempty j) moved)

theorem physical_phase_halves {active : Fin n → Option Nat} (nonempty : ∃ i, active i ≠ none) :
    2 * (activePositions (layoutOfActive active nonempty).next).card ≤ (activePositions active).card := by
  let kept := activePositions (layoutOfActive active nonempty).next
  let dropped := kept.image (previousActive active nonempty)
  have card : dropped.card = kept.card := by
    apply Finset.card_image_iff.mpr
    intro a ha b hb same
    exact previous_active_injective nonempty
      (next_adoption nonempty (mem_active.mp ha)).1
      (next_adoption nonempty (mem_active.mp hb)).1 same
  have separate : Disjoint kept dropped := by
    apply Finset.disjoint_left.mpr
    intro i keptI dropI
    obtain ⟨j,keptJ,rfl⟩ := Finset.mem_image.mp dropI
    have pair := (next_adoption nonempty (mem_active.mp keptJ)).2.2.2
    have other := (next_adoption nonempty (mem_active.mp keptI)).2.2.1
    omega
  have contained : kept ∪ dropped ⊆ activePositions active := by
    intro i member
    rcases Finset.mem_union.mp member with stays | discarded
    · exact mem_active.mpr (next_adoption nonempty (mem_active.mp stays)).1
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp discarded
      exact mem_active.mpr (previous_active nonempty j)
  have packing := Finset.card_le_card contained
  rw [Finset.card_union_of_disjoint separate,card] at packing
  exact (by omega : 2*kept.card ≤ (activePositions active).card)

private theorem previous_surjective {active : Fin n → Option Nat} (nonempty : ∃ i, active i ≠ none)
    {target : Fin n} (top : active target ≠ none) :
    ∃ i, active i ≠ none ∧ previousActive active nonempty i = target := by
  let prevOf (i : {i : Fin n // active i ≠ none}) : {i : Fin n // active i ≠ none} :=
    ⟨previousActive active nonempty i.val, previous_active nonempty i.val⟩
  have injective : Function.Injective prevOf := by
    intro i j same
    exact Subtype.ext (previous_active_injective nonempty i.property j.property (congrArg Subtype.val same))
  obtain ⟨i,hit⟩ := Finite.surjective_of_injective injective ⟨target,top⟩
  exact ⟨i.val,i.property,congrArg Subtype.val hit⟩

theorem next_retains_value {active : Fin n → Option Nat} (nonempty : ∃ i, active i ≠ none)
    (unique : distinctCandidates active) {top : Fin n} (present : active top ≠ none)
    (maximal : ∀ i, active i ≠ none → candidateValue active i ≤ candidateValue active top)
    {other : Fin n} (otherActive : active other ≠ none) (different : other ≠ top) :
    ∃ i, (layoutOfActive active nonempty).next i = some (candidateValue active top) := by
  obtain ⟨i,here,previous⟩ := previous_surjective nonempty present
  have strict (j : Fin n) (alive : active j ≠ none) (ne : j ≠ top) :
      candidateValue active j < candidateValue active top :=
    lt_of_le_of_ne (maximal j alive) (fun same => ne (unique alive present same))
  have notEqual : i ≠ top := by
    intro same
    subst i
    exact previous_active_ne nonempty different otherActive previous
  have larger := max_lt (strict i here notEqual)
    (strict (previousActive active nonempty top) (previous_active nonempty top)
      (previous_active_ne nonempty different otherActive))
  refine ⟨i,?_⟩
  rw [comparison_formula nonempty here,previous,ite_eq_left larger]

private theorem sole_phase_retires {active : Fin n → Option Nat} (nonempty : ∃ i, active i ≠ none)
    {top : Fin n} (only : ∀ i, active i ≠ none → i = top) :
    (layoutOfActive active nonempty).next = fun _ => none := by
  funext i
  by_cases here : active i ≠ none
  · have same := only i here
    subst i
    have returns := only (previousActive active nonempty top) (previous_active nonempty top)
    rw [comparison_formula nonempty here,returns]
    simp
  · have inactive : active i = none := Classical.not_not.mp here
    simp [PhaseLayout.next,layoutOfActive,inactive]

/-- This relation connects successive active layouts. No synchronous
scheduler is assumed for the operational execution. -/
inductive PhaseChain : (Fin n → Option Nat) → List (PhaseLayout n) → (Fin n → Option Nat) → Prop
  | nil (active : Fin n → Option Nat) : PhaseChain active [] active
  | cons (phase : PhaseLayout n) {trailing : List (PhaseLayout n)} {final : Fin n → Option Nat} :
      (nonempty : ∃ i, phase.active i ≠ none) →
      distinctCandidates phase.active →
      phase = layoutOfActive phase.active nonempty →
      PhaseChain phase.next trailing final → PhaseChain phase.active (phase :: trailing) final

def streamOf (blocks : List (PhaseLayout n)) (e : Fin n) : List Nat :=
  blocks.flatMap (fun phase => phase.linkBlock e)

theorem PhaseChain.evaluate_selection {active final : Fin n → Option Nat} {blocks : List (PhaseLayout n)}
    (chain : PhaseChain active blocks final) (i : Fin n) {s : Local} {past : List Nat}
    (start : AtPhaseBoundary (active i) past s) : ∃ trace t,
      ControlRun (withMoreInput s (streamOf blocks (prev i))) trace t ∧
        AtPhaseBoundary (final i) (past ++ streamOf blocks i) t ∧
      (t.status = .searching ↔ s.status = .searching ∧
        ∀ phase ∈ blocks, ¬ phase.matchesAt i) := by
  induction chain generalizing s past with
  | nil active =>
    refine ⟨[],s,?_,?_,by simp⟩
    · simpa [streamOf,withMoreInput] using ControlRun.nil s
    · simpa [streamOf] using start
  | @cons phase blocks final _ _ _ chain ind =>
    obtain ⟨first,t,blockStep,boundary,firstStatus⟩ := evaluate_phase_block phase i start
    obtain ⟨rest,u,tailStep,done,restStatus⟩ := ind boundary
    have added := blockStep.withMoreInput (streamOf blocks (prev i))
    have combined := added.append tailStep
    refine ⟨first ++ rest,u,?_,?_,?_⟩
    · simpa [withMoreInput,streamOf,List.append_assoc] using combined
    · simpa [streamOf,List.append_assoc] using done
    · rw [restStatus,firstStatus]
      constructor
      · rintro ⟨⟨searches,notHere⟩,notLater⟩
        refine ⟨searches,fun p member => ?_⟩
        rcases List.mem_cons.mp member with eq | more
        · simpa [eq] using notHere
        · exact notLater p more
      · rintro ⟨searches,neverMatches⟩
        exact ⟨⟨searches,neverMatches phase List.mem_cons_self⟩,
          fun p member => neverMatches p (List.mem_cons_of_mem _ member)⟩

theorem PhaseChain.evaluate {active final : Fin n → Option Nat} {blocks : List (PhaseLayout n)}
    (chain : PhaseChain active blocks final) (i : Fin n) {s : Local} {past : List Nat}
    (start : AtPhaseBoundary (active i) past s) : ∃ trace t,
      ControlRun (withMoreInput s (streamOf blocks (prev i))) trace t ∧
        AtPhaseBoundary (final i) (past ++ streamOf blocks i) t := by
  obtain ⟨trace,t,run,boundary,_⟩ := chain.evaluate_selection i start
  exact ⟨trace,t,run,boundary⟩

/-- A complete contracting sequence of cyclic layouts gives a closed stream
certificate for the actual asynchronous protocol. -/
def certificate_of_phase_chain (uid : Fin n → Nat) {blocks : List (PhaseLayout n)}
    (chain : PhaseChain (fun i => some (uid i)) blocks (fun _ => none)) :
    StreamCertificate uid where
  stream := streamOf blocks
  closed i k := by
    have start : AtPhaseBoundary (some (uid i)) [] (initial (uid i)) := ⟨rfl,rfl,rfl⟩
    obtain ⟨trace,t,localRun,finished⟩ := chain.evaluate i start
    have permitted : ControlRun (referenceFrame (uid i) (streamOf blocks (prev i)) 0) trace t := by
      simpa [referenceFrame,withMoreInput,initial] using localRun
    have reached : referenceFrame (uid i) (streamOf blocks (prev i)) trace.length = t := by
      simpa using permitted.reference_replay
    apply reference_output_of_terminal (uid i) (streamOf blocks (prev i)) (streamOf blocks i) trace.length
    · rw [reached]
      simp [nextControl,perform,finished.mode,phaseMode,finished.incoming]
    · rw [reached]
      simpa using finished.outgoing

/-- Every nonempty active ring with distinct candidate values has a finite
terminating phase chain. If m is a covering exponent for the active count,
there are at most m contractions followed by one terminal phase. -/
theorem phase_chain_exists (active : Fin n → Option Nat) (nonempty : ∃ i, active i ≠ none)
    (unique : distinctCandidates active) (m : Nat) (bound : (activePositions active).card ≤ 2^m) :
    ∃ blocks, PhaseChain active blocks (fun _ => none) ∧ blocks.length ≤ m+1 := by
  induction m generalizing active with
  | zero =>
    have witnessed := nonempty
    obtain ⟨top,present⟩ := witnessed
    have one : (activePositions active).card ≤ 1 := by simpa using bound
    have only (i : Fin n) (here : active i ≠ none) : i = top :=
      Finset.card_le_one.mp one i (mem_active.mpr here) top (mem_active.mpr present)
    let phase := layoutOfActive active nonempty
    have ends : phase.next = fun _ => none := sole_phase_retires nonempty only
    have tail : PhaseChain phase.next [] (fun _ => none) := by rw [ends]; exact .nil _
    exact ⟨[phase],.cons phase nonempty unique rfl tail,by simp⟩
  | succ m ind =>
    let phase := layoutOfActive active nonempty
    have witnessed := nonempty
    obtain ⟨someNode,someActive⟩ := witnessed
    obtain ⟨top,found,maximal⟩ := Finset.exists_max_image (activePositions active)
      (candidateValue active) ⟨someNode,mem_active.mpr someActive⟩
    by_cases another : ∃ i, i ≠ top ∧ active i ≠ none
    · obtain ⟨other,different,otherActive⟩ := another
      obtain ⟨winner,kept⟩ := next_retains_value nonempty unique (mem_active.mp found)
        (fun i here => maximal i (mem_active.mpr here)) otherActive different
      have nextNonempty : ∃ i, phase.next i ≠ none := ⟨winner,by simp [phase,kept]⟩
      have packed := physical_phase_halves nonempty
      rw [pow_succ] at bound
      have nextBound : (activePositions phase.next).card ≤ 2^m := by
        change 2 * (activePositions phase.next).card ≤ (activePositions active).card at packed
        omega
      obtain ⟨blocks,tail,le⟩ := ind phase.next nextNonempty (next_distinct nonempty unique) nextBound
      exact ⟨phase::blocks,.cons phase nonempty unique rfl tail,by simp; omega⟩
    · have only (i : Fin n) (here : active i ≠ none) : i = top := by
        by_contra different
        exact another ⟨i,different,here⟩
      have ends : phase.next = fun _ => none := sole_phase_retires nonempty only
      have tail : PhaseChain phase.next [] (fun _ => none) := by rw [ends]; exact .nil _
      exact ⟨[phase],.cons phase nonempty unique rfl tail,by simp⟩

private theorem matching_position_only {active : Fin n → Option Nat}
    (nonempty : ∃ j, active j ≠ none) (different : distinctCandidates active) {i : Fin n}
    (matchesHere : (layoutOfActive active nonempty).matchesAt i) :
    ∀ j, active j ≠ none → j = i := by
  have sameValue : active i = some (candidateValue active (previousActive active nonempty i)) :=
    matchesHere
  have here : active i ≠ none := by rw [sameValue]; simp
  have sameUid : candidateValue active i = candidateValue active (previousActive active nonempty i) := by
    unfold candidateValue at *
    rw [sameValue]
    rfl
  have fixed := different here (previous_active nonempty i) sameUid
  intro j activeJ
  by_contra! differentPosition
  exact previous_active_ne nonempty differentPosition activeJ fixed.symm

private theorem only_position_matches {active : Fin n → Option Nat}
    (nonempty : ∃ j, active j ≠ none) {i : Fin n} (here : active i ≠ none)
    (only : ∀ j, active j ≠ none → j = i) :
    (layoutOfActive active nonempty).matchesAt i := by
  have fixed := only (previousActive active nonempty i) (previous_active nonempty i)
  change active i = some (candidateValue active (previousActive active nonempty i))
  rw [fixed]
  cases mode : active i with
  | none => exact (here mode).elim
  | some v => simp [candidateValue,mode]

private theorem PhaseChain.empty_of_no_active {active final : Fin n → Option Nat}
    {blocks : List (PhaseLayout n)} (chain : PhaseChain active blocks final)
    (empty : active = fun _ => none) : blocks = [] := by
  cases chain with
  | nil => rfl
  | @cons phase rest final nonempty _ _ _ =>
    obtain ⟨i,here⟩ := nonempty
    rw [empty] at here
    contradiction

/-- The terminal phase is the only phase where a first read can match.
Its last active node holds the original maximum candidate value. -/
theorem PhaseChain.unique_maximum_match {active final : Fin n → Option Nat}
    {blocks : List (PhaseLayout n)} (chain : PhaseChain active blocks final)
    (empty : final = fun _ => none) (maximum : Nat)
    (present : ∃ i, active i = some maximum)
    (upper : ∀ i, active i ≠ none → candidateValue active i ≤ maximum) :
    ∃ leader, (∃ p ∈ blocks, p.matchesAt leader) ∧
      ∀ i p, p ∈ blocks → p.matchesAt i → i = leader ∧ p.active i = some maximum := by
  induction chain with
  | nil active =>
    obtain ⟨i,here⟩ := present
    rw [empty] at here
    contradiction
  | @cons phase rest final nonempty distinct canonical chain ind =>
    obtain ⟨top,presentTop⟩ := present
    have topActive : phase.active top ≠ none := by rw [presentTop]; simp
    by_cases another : ∃ j, j ≠ top ∧ phase.active j ≠ none
    · obtain ⟨other,notTop,otherActive⟩ := another
      have topValue : candidateValue phase.active top = maximum := by
        simp [candidateValue,presentTop]
      have preserve := next_retains_value nonempty distinct topActive
        (fun j there => topValue.symm ▸ upper j there) otherActive notTop
      have successorPresent : ∃ i, phase.next i = some maximum := by
        obtain ⟨i,retained⟩ := preserve
        exact ⟨i,by simpa [← canonical,topValue] using retained⟩
      have successorUpper (i : Fin n) (there : phase.next i ≠ none) :
          candidateValue phase.next i ≤ maximum := by
        have atCanonical : (layoutOfActive phase.active nonempty).next i ≠ none := by
          simpa [← canonical] using there
        have elected := (next_adoption nonempty atCanonical).2.1
        have valueEq : candidateValue phase.next i =
            candidateValue phase.active (previousActive phase.active nonempty i) := by
          simp [candidateValue,← canonical] at elected ⊢
          rw [elected]
          rfl
        rw [valueEq]
        exact upper _ (previous_active nonempty i)
      obtain ⟨leader,⟨selected,member,hit⟩,only⟩ := ind empty successorPresent successorUpper
      refine ⟨leader,⟨selected,List.mem_cons_of_mem _ member,hit⟩,?_⟩
      intro i p inList matchesHere
      rcases List.mem_cons.mp inList with same | later
      · subst p
        have hitCanonical : (layoutOfActive phase.active nonempty).matchesAt i := by
          simpa [← canonical] using matchesHere
        have sole := matching_position_only nonempty distinct hitCanonical
        exact (notTop ((sole other otherActive).trans (sole top topActive).symm)).elim
      · exact only i p later matchesHere
    · have sole (i : Fin n) (there : phase.active i ≠ none) : i = top := by
        by_contra bad
        exact another ⟨i,bad,there⟩
      have now := only_position_matches nonempty topActive sole
      have stops : phase.next = fun _ => none := by
        simpa [← canonical] using sole_phase_retires nonempty sole
      have noTail := chain.empty_of_no_active stops
      subst rest
      refine ⟨top,⟨phase,by simp,by simpa [← canonical] using now⟩,?_⟩
      intro i p inList matchThere
      have same : p = phase := by simpa using inList
      subst p
      have activeI : phase.active i ≠ none := by
        rw [matchThere]
        simp
      have eq : i = top := sole i activeI
      subst i
      exact ⟨rfl,presentTop⟩

theorem streamOf_length (blocks : List (PhaseLayout n)) (e : Fin n) :
    (streamOf blocks e).length = 2*blocks.length := by
  induction blocks with
  | nil => rfl
  | cons hd tail prior =>
    simp [streamOf,PhaseLayout.linkBlock] at *
    omega

open scoped BigOperators in
/-- A terminating chain of paired phase blocks bounds the actual
single-hop sends on any failure-free schedule. -/
theorem sends_le_phase_chain {uid : Fin n → Nat} {blocks : List (PhaseLayout n)}
    (chain : PhaseChain (fun i => some (uid i)) blocks (fun _ => none))
    {r : IOA.Path (Config n) (Act n)} (run : r.IsExecution (network uid))
    (live : NoStops r) (k : Nat) :
    IOA.PointToPoint.sendCount r k ≤ 2*n*blocks.length := by
  have bound := send_count_le_stream_lengths (cert := certificate_of_phase_chain uid chain) run live k
  change IOA.PointToPoint.sendCount r k ≤ ∑ i, (streamOf blocks i).length at bound
  simpa [streamOf_length,Nat.mul_assoc,Nat.mul_left_comm] using bound

/-- The actual number of sends in any failure-free initialized execution
is bounded by two sends per edge per abstract phase. -/
theorem sends_le_logarithmic {uid : Fin n → Nat} (unique : Function.Injective uid)
    {r : IOA.Path (Config n) (Act n)} (run : r.IsExecution (network uid))
    (live : NoStops r) (k : Nat) :
    IOA.PointToPoint.sendCount r k ≤ 2*n*(Nat.clog 2 n+1) := by
  have nonempty : ∃ i : Fin n, (some (uid i) : Option Nat) ≠ none :=
    ⟨⟨0,Nat.pos_of_ne_zero (NeZero.ne n)⟩,by simp⟩
  have distinct : distinctCandidates (fun i => some (uid i)) := by
    intro i j _ _ equal
    exact unique equal
  have count : (activePositions (fun i => some (uid i))).card = n := by simp [activePositions]
  obtain ⟨blocks,chain,le⟩ := phase_chain_exists (fun i => some (uid i)) nonempty distinct
    (Nat.clog 2 n) (by rw [count]; exact Nat.le_pow_clog (by decide) n)
  exact (sends_le_phase_chain chain run live k).trans (Nat.mul_le_mul_left _ le)

end CyclicBlocks

end DistributedAlgorithms.AsyncPeterson
