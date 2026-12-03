import DistributedAlgorithms.SharedMemory.AtomicSubstitution

open DistributedAlgorithms.SharedMemory.AtomicSubstitution
open DistributedAlgorithms.SharedMemory.CanonicalObject
open DistributedAlgorithms.IOA

#print axioms finite_substitution
#print axioms windowsFromPlacement_valid
#print axioms wrapper_stopped_port_relocation
#print axioms client_replay_at_immediate_cuts
#print axioms completed_invocation_selected
#print axioms substitution_from_cell_witnesses
#print axioms ready_serialized_rank
#print axioms finished_live_port_relocation
#print axioms substitution_with_ready_states
#print axioms fair_substitution_of_ready_reconstruction

namespace SubstitutionControls

private def register : VariableType Nat (Option Nat) Nat where
  init := 0
  apply v request := match request with
    | none => (v, v)
    | some new => (v, new)

private def history : Nat → ExtAction (Option Nat) Nat
  | 0 => .invoke 0 none
  | 1 => .invoke 1 (some 5)
  | n+2 => .stop n

private def tiedCuts : Nat → List Nat
  | 2 => [1, 0]
  | _ => []

-- The object witness may serialize the later invocation first at a tied cut.
-- The earlier read then returns the value written at that same cut.
example : objectTable (objectBlockRows register history tiedCuts 1) = [(1, 0), (0, 5)] := rfl

private def stoppedTrace : Word (ImplEvent Bool Nat Unit Unit Unit Unit) :=
  Word.ofList [.user true 7, .inv true (), .stop true ()]

private def pendingCut : CutSchedule Bool Nat := fun n =>
  if n = 2 then [⟨true, 1⟩] else []

-- A selected pending access at the stop's cut preserves the visible stop.
example : (contractWord pendingCut stoppedTrace).filterMap SpecEvent.toExtern =
    Word.ofList [.user true 7, .stop true ()] := by
  rw [contractWord_preserves_external]
  unfold stoppedTrace
  rw [Word.filterMap_ofList]
  rfl

end SubstitutionControls

namespace FiniteSubstitutionControls

open DistributedAlgorithms.SharedMemory.AtomicComposition (Completes)

private abbrev Action := ImplEvent Unit Unit Unit Unit Unit Unit
private def trace : Word Action := Word.ofList [.inv () (), .resp () ()]
private def phase : Nat → ClientPhase Nat Unit
  | 0 => .running 0
  | 1 => .blocked 0 ()
  | _ => .running 7
private def visible (_ : Unit) (_ : Nat) (_ : Unit) (_ : Nat) : Prop := True
private def invokes (_ : Unit) (_ : Nat) (_ : Unit) : Prop := True
private def returns (_ : Unit) (_ : Nat) (_ _ : Unit) (post : Nat) : Prop := post = 7

private def traceRun (p : Unit) :
    WordReplay (BlockingStep p (visible p) (invokes p) (returns p)) (.running 0) trace := by
  cases p
  refine ⟨phase,rfl,?_,?_⟩
  · intro n a seen
    match n with
    | 0 =>
      have h : a = .inv () () := Option.some.inj seen.symm
      subst a
      exact BlockingStep.invoke trivial
    | 1 =>
      have h : a = .resp () () := Option.some.inj seen.symm
      subst a
      exact BlockingStep.respond rfl
    | n+2 => simp [trace, Word.ofList] at seen
  · intro n missing
    match n with
    | 0 | 1 => contradiction
    | n+2 => rfl

private def issued : Call Unit Unit := ⟨⟨(), ()⟩, 0, 1⟩
private def entries : CallEntries Unit Unit
  | 0 => some (issued, 1)
  | _ => none

private theorem selected : WindowSelection entries trace := by
  have record {i a k} (hit : entries i = some (a,k)) : i = 0 ∧ a = issued ∧ k = 1 := by
    cases i with
    | zero =>
      obtain ⟨eq1,eq2⟩ := Prod.mk.inj (Option.some.inj hit)
      exact ⟨rfl,eq1.symm,eq2.symm⟩
    | succ i => contradiction
  refine ⟨?_,?_,?_,?_⟩
  · intro i a k hit
    obtain ⟨rfl,rfl,rfl⟩ := record hit
    rfl
  · intro i a k hit
    obtain ⟨rfl,rfl,rfl⟩ := record hit
    exact ⟨(),rfl⟩
  · intro i a k hit
    obtain ⟨rfl,rfl,rfl⟩ := record hit
    exact ⟨by decide,by decide⟩
  · intro i a k j _ hit after before _
    obtain ⟨rfl,rfl,rfl⟩ := record hit
    change j < 1 at before
    omega

private theorem complete (p : Unit) : Completes (InvokesAt p) (RepliesAt p) trace := by
  cases p
  intro n a seen inv
  match n with
  | 0 =>
    exact ⟨1, .resp () (), by decide, rfl, rfl⟩
  | 1 =>
    have h : a = .resp () () := Option.some.inj seen.symm
    subst a
    exact False.elim inv
  | n+2 => simp [trace, Word.ofList] at seen

private theorem contract (p : Unit) : ClientObjectContract (traceRun p) entries id id := by
  cases p
  refine ⟨?_,?_,?_⟩
  · intro _ _ _ req _ _ _
    cases req
    rfl
  · intro i _ req reply call _
    cases req
    cases reply
    match i with
    | 0 => exact ⟨issued,1,rfl,rfl,rfl⟩
    | 1 => exact nomatch Option.some.inj call
    | i+2 => simp [trace, Word.ofList] at call
  · intro i a k saved record _ _ missing
    have index : i = 0 := by cases i with
      | zero => rfl
      | succ i => contradiction
    subst i
    exact (missing ⟨1,by decide,(),rfl⟩).elim

private def chosen := recordedSchedule entries (recordedCut entries)

/-- The actual completed invocation reaches its resume state even when the
queried source boundary is beyond the end of a finite implementation. -/
example : ∃ replay : WordReplay
      (jointStep (participates (fun (_ : Unit) => ())) (coordinateStep
        (fun p => OriginalClientStep p (visible p) (fun s op t => returns p s op op t))
        (fun (_ : Unit) (_ : Unit) (_ : SpecEvent Unit Unit Unit Unit) (_ : Unit) => True)))
      (rebuiltInitial (fun (_ : Unit) => (0 : Nat)) (fun (_ : Unit) => ()))
      (contractWord chosen trace),
    replay.state (Word.blockOffset (abstractBlock trace chosen) 7) (.inl ()) = .active 7 := by
  have cells (x : Unit) :
      WordReplay (fun (_ : Unit) (_ : SpecEvent Unit Unit Unit Unit) (_ : Unit) => True) ()
        ((contractWord chosen trace).filter fun e => participates (fun (_ : Unit) => ()) e (.inr x)) :=
    ⟨fun _ => (), rfl, fun _ _ _ => trivial, fun _ _ => rfl⟩
  obtain ⟨replay,_,atReady⟩ := substitution_with_ready_states selected traceRun id id contract
    (fun p => Or.inl (complete p)) (fun _ => ()) chosen (fun _ => List.Perm.refl _)
    _ (fun _ => ()) cells
  exact ⟨replay,atReady () 7 7 (ready_at_finished_word (complete ()) 7 rfl) rfl⟩

end FiniteSubstitutionControls
