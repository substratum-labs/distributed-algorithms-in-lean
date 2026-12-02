import DistributedAlgorithms.IOA.SafetyPreservation

/-! Alternating outputs in Lynch, *Distributed Algorithms*, §8.5.4,
Example 8.5.5, printed pp. 223–224. -/
namespace DistributedAlgorithms.IOA.HandshakePreservation

inductive Action where
  | a | b
  deriving DecidableEq

open Action

def other : Action → Action
  | a => b
  | b => a

/-- The letter at position n when the first turn is p. -/
def letter (p : Action) : Nat → Action
  | 0 => p
  | n+1 => letter (other p) n

/-- The prefix order includes the empty word and the full infinite stream. -/
def alternating : TraceProperty Action where
  sig := { role := fun _ => .output, noInternal := fun _ => by decide }
  accepts w := w ≤ Word.ofStream (letter a)
  accepts_over := fun _ _ _ _ => rfl

theorem alternating_isSafety : alternating.IsSafety where
  nonempty := ⟨Word.ofList [], by intro i x hit; simp [Word.ofList] at hit⟩
  prefixClosed accepted pre := le_trans pre accepted
  limitClosed _ _ accepted _ lub := lub.2 (by rintro _ ⟨n, rfl⟩; exact accepted n)

/-- Input b resets the initiator at every turn. -/
def initiator : Automaton Action Action where
  role | .a => .output | .b => .input
  initial s := s = a
  step s x t := match x with
    | .a => s = a ∧ t = b
    | .b => t = a
  initialized := ⟨a, rfl⟩
  step_labeled := by intro _ x _ _; cases x <;> decide
  input_enabled := by
    intro _ x h
    cases x with
    | a => contradiction
    | b => exact ⟨a, rfl⟩

/-- State coordinates are (turn, error). In error every action is a self-loop. -/
def responder : Automaton (Action × Bool) Action where
  role | .a => .input | .b => .output
  initial s := s = (a, false)
  step s x t := if s.2 then t = s else
    match x with
    | .a => t = (b, s.1 == b)
    | .b => s.1 = b ∧ t = (a, false)
  initialized := ⟨(a, false), rfl⟩
  step_labeled := by intro _ x _ _; cases x <;> decide
  input_enabled := by
    intro s x h
    cases x with
    | a => cases s with | mk p err => cases err <;> exact ⟨_, rfl⟩
    | b => contradiction

private theorem cons_prefix (x p : Action) (xs : List Action) :
    Word.ofList (x :: xs) ≤ Word.ofStream (letter p) ↔
    x = p ∧ Word.ofList xs ≤ Word.ofStream (letter (other p)) := by
  constructor
  · intro h
    exact ⟨(Option.some.inj (h (i := 0) rfl)).symm, fun {i y} hit => h (i := i+1) hit⟩
  · rintro ⟨rfl, tail⟩ i y hit
    cases i with
    | zero => exact hit
    | succ i => exact tail (i := i) hit

/-- Follow an accepted history from its prescribed turn. At the boundary the
local output guard decides which one-letter extension is possible. -/
private theorem extend_output (A : Automaton S Action) (ready : Action → S)
    (advance : ∀ p t, A.step (ready p) p t → t = ready (other p))
    (guarded : ∀ p x t, A.role x = .output → A.step (ready p) x t → x = p)
    (xs : List Action) (p x : Action) (t : S) (out : A.role x = .output)
    (pre : Word.ofList xs ≤ Word.ofStream (letter p))
    (run : Execution A (ready p) (xs ++ [x]) t) :
    Word.ofList (xs ++ [x]) ≤ Word.ofStream (letter p) := by
  induction xs generalizing p with
  | nil =>
    cases run with
    | cons step _ =>
      apply (cons_prefix ..).2
      exact ⟨guarded _ _ _ out step, by intro i y hit; simp [Word.ofList] at hit⟩
  | cons y ys ih =>
    obtain ⟨rfl, tail⟩ := (cons_prefix ..).1 pre
    cases run with
    | cons step rest =>
      rw [advance _ _ step] at rest
      exact (cons_prefix ..).2 ⟨rfl, ih _ tail rest⟩

/-- Both letters are external to each component, so the finite trace premise
of nextOutput supplies an execution of the entire one-letter extension. -/
private theorem preserves_of_guards (A : Automaton S Action) (ready : Action → S)
    (start : ∀ s, A.initial s → s = ready a)
    (roles : ∀ x, A.role x = .input ∨ A.role x = .output)
    (advance : ∀ p t, A.step (ready p) p t → t = ready (other p))
    (guarded : ∀ p x t, A.role x = .output → A.step (ready p) x t → x = p) :
    alternating.Preserves A where
  excludesInternal x _ := by rcases roles x with h | h <;> simp [h]
  excludesOutput _ h := by contradiction
  nextOutput xs x _ out pre tr := by
    have full (ys : List Action) : ys.filter (signature A) = ys := by
      apply List.filter_eq_self.mpr
      intro y _
      rcases roles y with h | h <;> simp [signature, h]
    have propertyFilter (ys : List Action) : ys.filter alternating.sig.external = ys :=
      List.filter_eq_self.mpr (fun _ _ => rfl)
    rw [Word.filter_ofList, full] at tr
    rw [Word.filter_ofList, propertyFilter] at pre ⊢
    obtain ⟨s, t, events, init, run, obs⟩ := (isTrace_ofList_iff_finiteTrace ..).1 tr
    have visible : trace A events = events := by
      apply List.filter_eq_self.mpr
      intro y _
      rcases roles y with h | h <;> simp [external, h]
    rw [visible] at obs
    rw [start _ init, obs] at run
    exact extend_output A ready advance guarded xs a x t out pre run

theorem initiator_preserves : alternating.Preserves initiator := by
  apply preserves_of_guards initiator id (fun _ h => h)
  · intro x; cases x <;> decide
  · intro p t step
    cases p with
    | a => exact step.2
    | b => exact step
  · intro p x t out step
    cases x with
    | a => exact step.1.symm
    | b => contradiction

theorem responder_preserves : alternating.Preserves responder := by
  apply preserves_of_guards responder (fun p => (p, false)) (fun _ h => h)
  · intro x; cases x <;> decide
  · intro p t step
    cases p with
    | a => exact step
    | b => exact step.2
  · intro p x t out step
    cases x with
    | a => contradiction
    | b => exact step.1.symm

def LocalState : Bool → Type
  | false => Action
  | true => Action × Bool

def component : (i : Bool) → Automaton (LocalState i) Action
  | false => initiator
  | true => responder

theorem compatible : FamilyCompatible component where
  pairwise := by
    intro i j ne x
    cases i <;> cases j <;> cases x <;> first | exact (ne rfl).elim | decide
  finite_participation x := by
    refine ⟨[false, true], fun i => ?_⟩
    cases x <;> cases i <;> decide

noncomputable abbrev handshake := familyProduct component compatible

theorem output_role (x : Action) : handshake.role x = .output := by
  cases x with
  | a => exact familyRole_of_participant component compatible false a
  | b => exact familyRole_of_participant component compatible true b

theorem closed : handshake.IsClosed := fun x => by simp [output_role]

theorem alphabet : alternating.sig.external = external handshake := by
  funext x
  simp [external, output_role, alternating, ExternalSignature.external]

theorem signature_matches : alternating.sig.Matches handshake := by
  constructor <;> intro x <;> simp [output_role, alternating]

/-- The third clause of Theorem 8.11 applies to the ordinary word itself. -/
theorem trace_alternates {w : Word Action} (tr : IsTrace handshake w) :
    w ≤ Word.ofStream (letter a) := by
  have localProof (i : Bool) : alternating.Preserves (component i) := by
    cases i with
    | false => exact initiator_preserves
    | true => exact responder_preserves
  exact ((TraceProperty.family_safety_preservation compatible alternating_isSafety localProof).2
    closed tr).2 alphabet

end DistributedAlgorithms.IOA.HandshakePreservation
