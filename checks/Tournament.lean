import DistributedAlgorithms.MutualExclusion.TournamentTheorem

open DistributedAlgorithms.IOA
open DistributedAlgorithms.MutualExclusion
open DistributedAlgorithms.MutualExclusion.Tournament

#check DistributedAlgorithms.MutualExclusion.Tournament.assertion_10_5_6
#check DistributedAlgorithms.MutualExclusion.Tournament.assertion_10_5_7
#check DistributedAlgorithms.MutualExclusion.Tournament.lemma_10_18

-- Figure 10.9 and Example 10.5.1.
example : (comp (5 : Leaf 3) 1).bits.val = 1 ∧ role (5 : Leaf 3) 1 = 0 ∧
    opponents (5 : Leaf 3) 1 = {6,7} := by decide

example (h) (initial : Turns h) :
    (∀ x, (machine h).varStart (.turn x) (initial x)) ∧
    (∀ i, (machine h).varStart (.flag i) (0 : Fin (h+1))) := ⟨fun _ => trivial,fun _ => rfl⟩

example : next 0 0 = .grant := rfl

-- Grant, release, flag reset and done are distinct instructions even for
-- the singleton, whose turn alphabet is empty.
example (h) (i : Leaf h) :
    (machine h).port (i := i) (d := .output) .grant .grant .critical ∧
    (machine h).port (i := i) (d := .input) .release .critical .reset ∧
    (Access.reset (i := i)).result .reset (Fin.last h) = (.done,0) ∧
    (machine h).port (i := i) (d := .output) .done .done .rem :=
  ⟨⟨rfl,rfl⟩,rfl,rfl,rfl,rfl⟩

example : (Access.readTurn (i := (0 : Leaf 2)) 1).result (.round 1 .testTurn) 1 = (.grant,1) := rfl

example {h} {U : Collection (signature h)} {r : Path (Config U) (Label _)}
    (run : r.IsExecution (closed (machine h) U)) (n i j)
    (hi : At r n i = .critical) (hj : At r n j = .critical) : i = j :=
  mutex_at_prefix run n i j hi hj

namespace TournamentChecks

private abbrev users := returning (signature 2)
private abbrev State := Config users

local instance : DecidableEq (ports (Tournament.signature 2)).Var :=
  inferInstanceAs (DecidableEq (Register 2))

/-- Build a finite prefix one primitive at a time, checking readiness against
the state produced by the previous instruction. -/
private structure Boundary where
  state : State
  reach : Reachable (machine 2) users state

private def Boundary.append (b : Boundary) (s : State) (a : Label (signature 2))
    (step : (closed (machine 2) users).step b.state a s) : Boundary :=
  ⟨s,by obtain ⟨z,as,init,run⟩ := b.reach; exact ⟨z,as ++ [a],init,run.snoc step⟩⟩

private def initial : Boundary :=
  let s : State := (⟨fun _ => .rem,fun x => match x with
    | .turn _ => (1 : Fin 2)
    | .flag _ => (0 : Fin 3)⟩,fun _ => (.remainder,true))
  ⟨s,⟨s,[],⟨⟨fun _ => rfl,fun x => by cases x <;> first | rfl | trivial⟩,fun _ => rfl⟩,.nil _⟩⟩

private def Boundary.enter (b : Boundary) (i : Leaf 2) (src : b.state.2 i = (.remainder,true)) :
    Boundary :=
  let s := b.state
  let t : State := (⟨Function.update s.1.proc i (next 2 0),s.1.heap⟩,
    Function.update s.2 i (.trying,true))
  b.append t ⟨i,.port .input .tryEntry⟩ (by
    refine ⟨⟨⟨Function.update_self ..,rfl⟩,fun _ ne => Function.update_of_ne ne ..⟩,?_,
      fun _ ne => Function.update_of_ne ne ..⟩
    change (s.2 i).1 = _ ∧ (t.2 i).1 = _ ∧ (_ → (s.2 i).2 = true) ∧ (_ → (t.2 i).2 = false)
    change s.2 i = _ at src
    simp [s,t,src,Request.source,Request.target] at *)

/-- Update exactly the two components prescribed by the register semantics. -/
private def Boundary.act (b : Boundary) (i : Leaf 2) {x : Register 2} (a : Access i x)
    (ready : a.ready (localPC b.state i)) : Boundary :=
  let s := b.state
  let result := a.result (localPC s i) (s.1.heap x)
  let t : State := (⟨Function.update s.1.proc i result.1,Function.update s.1.heap x result.2⟩,s.2)
  b.append t ⟨i,.access x a⟩ ((access_step_iff a).mpr
    ⟨⟨ready,Prod.ext (Function.update_self ..) (Function.update_self ..),fun _ ne => Function.update_of_ne ne ..⟩,
      (fun _ ne => Function.update_of_ne ne ..),rfl,fun _ _ => rfl⟩)

-- 0 wins its own bottom node, publishes at the root and samples 2 low.
private def zeroBottom := ((initial.enter 0 rfl).act 0 (.setFlag 0) (by rfl)).act 0 (.setTurn 0) (by rfl)
private def zeroWon := zeroBottom.act 0 (.readFlag 0 1 (by decide))
  (by simp only [Access.ready]; exact ⟨_,_,by rfl,by decide,by decide⟩)
private def zeroRoot := (zeroWon.act 0 (.setFlag 1) (by rfl)).act 0 (.setTurn 1) (by rfl)
-- 3 could equally be the first opponent read at this boundary.
example : (Access.readFlag (i := (0 : Leaf 2)) 1 3 (by decide)).ready (localPC zeroRoot.state 0) := by
  exact ⟨_,_,by rfl,by decide,by decide⟩

private def sampled := zeroRoot.act 0 (.readFlag 1 2 (by decide))
  (by simp only [Access.ready]; exact ⟨_,_,by rfl,by decide,by decide⟩)

-- 2 now wins the other child and publishes at the root, without writing
-- the root turn. Meanwhile 0's still-unread opponent 3 is low.
private def twoBottom := ((sampled.enter 2 rfl).act 2 (.setFlag 0) (by rfl)).act 2 (.setTurn 0) (by rfl)
private def twoWon := twoBottom.act 2 (.readFlag 0 3 (by decide))
  (by simp only [Access.ready]; exact ⟨_,_,by rfl,by decide,by decide⟩)
private def pending := twoWon.act 2 (.setFlag 1) (by rfl)
private def finished := pending.act 0 (.readFlag 1 3 (by decide))
  (by simp only [Access.ready]; exact ⟨_,_,by rfl,by decide,by decide⟩)

/-- The real completion step is enabled although an atomic all-low test
and an immediate turn test would both fail. The critical grant is still due. -/
theorem stale_pass :
    Reachable (machine 2) users pending.state ∧ Reachable (machine 2) users finished.state ∧
    localPC pending.state 0 = .round 1 (.scan {3} {2}) ∧ flags pending.state 2 = 2 ∧
    localPC pending.state 2 = .round 1 .setTurn ∧
    turns pending.state (comp 0 1) = role (0 : Leaf 2) 1 ∧ localPC finished.state 0 = .grant ∧
    regionAt users finished.state 0 = .trying :=
  ⟨pending.reach,finished.reach,by decide,rfl,rfl,rfl,rfl,rfl⟩

-- At this concrete stale-sample boundary, the waiting process has a
-- controlled read available, while the idle leaf has no controlled step.
example : Enabled (machine 2) users pending.state 0 ∧
    ¬ Enabled (machine 2) users pending.state 1 := by
  refine ⟨(active_iff_enabled pending.reach 0).mp (.inl rfl), ?_⟩
  intro enabled
  have active := (active_iff_enabled pending.reach 1).mpr enabled
  rcases active with he | he <;> cases he

-- In a pass containing a high read, the remaining opponent is read before
-- the turn. An own-role turn read starts a fresh pass, discarding its history.
private def twoRoot := finished.act 2 (.setTurn 1) (by rfl)
private def high := twoRoot.act 2 (.readFlag 1 0 (by decide))
  (by simp only [Access.ready]; exact ⟨_,_,by rfl,by decide,by decide⟩)
private def test := high.act 2 (.readFlag 1 1 (by decide))
  (by simp only [Access.ready]; exact ⟨_,_,by rfl,by decide,by decide⟩)
private def retry := test.act 2 (.readTurn 1) (by rfl)

theorem full_pass_then_turn :
    Reachable (machine 2) users retry.state ∧ localPC high.state 2 = .round 1 (.scan {1} ∅) ∧
    localPC test.state 2 = .round 1 .testTurn ∧
    localPC retry.state 2 = .round 1 (.scan (opponents 2 1) ∅) :=
  ⟨retry.reach,by decide,rfl,rfl⟩

#print axioms stale_pass
#print axioms full_pass_then_turn
end TournamentChecks

#print axioms access_step_iff
#print axioms turn_access_iff
#print axioms flag_write_iff
#print axioms flag_read_iff
#print axioms read_preserves_heap
#print axioms reachable_invariant
#print axioms side_unique_of_history
#print axioms reachable_competitor_flag
#print axioms saved_competitor_turn
#print axioms assertion_10_5_7
#print axioms assertion_10_5_6
#print axioms lemma_10_18
#print axioms mutex_at_prefix
