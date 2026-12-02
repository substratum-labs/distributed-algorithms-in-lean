import DistributedAlgorithms.IOA.SafetyPreservation
import DistributedAlgorithms.IOA.TracePropertyComposition

open DistributedAlgorithms.IOA

namespace IOASafetyPreservationChecks

inductive Action where
  | grant | tick | housekeeping | foreign
  deriving DecidableEq

/-- The single state loops on every action in the signature. -/
def loops (role : Action → Role) : Automaton Unit Action where
  role := role
  initial _ := True
  step _ a _ := role a ≠ .absent
  initialized := ⟨(), trivial⟩
  step_labeled := id
  input_enabled _ _ input := ⟨(), by simp [input]⟩

def source (tickRole : Role) := loops fun
  | .grant => .output
  | .tick => tickRole
  | .housekeeping => .internal
  | .foreign => .absent

/-- When tick is a property input it belongs to the alphabet, but the
language still forbids it. The only accepted letters are grants. -/
def grants (observeTick : Bool) : TraceProperty Action where
  sig := {
    role := fun
      | .grant => .output
      | .tick => if observeTick then .input else .absent
      | .housekeeping | .foreign => .absent
    noInternal := by intro a; cases a <;> cases observeTick <;> decide }
  accepts w := w.Over (· == .grant)
  accepts_over hw i a ha := by
    obtain rfl : a = .grant := beq_iff_eq.mp (hw i a ha)
    rfl

theorem grants_safe (observeTick : Bool) : (grants observeTick).IsSafety where
  nonempty := ⟨Word.ofList [], (Word.over_ofList_iff ..).2 (by simp)⟩
  prefixClosed accepted pre := Word.over_of_prefix pre accepted
  limitClosed _ inc accepted _ limit := by
    intro k a hit
    obtain ⟨n, hn⟩ := (Word.get?_iff_of_isLUB inc limit k a).1 hit
    exact accepted n k a hn

private theorem append_permitted {flag : Bool} {xs : List Action} {a : Action}
    (accepted : (grants flag).accepts ((Word.ofList xs).filter (grants flag).sig.external))
    (allowed : (grants flag).sig.external a = true → a = .grant) :
    (grants flag).accepts ((Word.ofList (xs ++ [a])).filter (grants flag).sig.external) := by
  rw [Word.filter_ofList] at accepted ⊢
  apply (Word.over_ofList_iff ..).2
  intro b hb
  obtain ⟨mem, visible⟩ := List.mem_filter.mp hb
  rcases List.mem_append.mp mem with old | last
  · exact (Word.over_ofList_iff ..).1 accepted b (List.mem_filter.mpr ⟨old, visible⟩)
  · obtain rfl := List.mem_singleton.mp last
    exact beq_iff_eq.mpr (allowed visible)

private theorem source_preserves (flag : Bool) (tickRole : Role)
    (aligned : flag = true → tickRole = .input) : (grants flag).Preserves (source tickRole) where
  excludesInternal a := by
    cases a <;> cases flag <;> simp_all [grants, ExternalSignature.external, source, loops]
  excludesOutput a := by cases a <;> cases flag <;> simp_all [grants, source, loops]
  nextOutput _ a _ output accepted _ := by
    apply append_permitted accepted
    cases a <;> cases flag <;> simp_all [grants, ExternalSignature.external, source, loops]

private theorem visible_trace (role : Action → Role) (xs : List Action)
    (visible : ∀ a ∈ xs, external (loops role) a = true) : IsTrace (loops role) (Word.ofList xs) := by
  apply (isTrace_ofList_iff_finiteTrace ..).2
  refine ⟨(), (), xs, trivial, ?_, List.filter_eq_self.mpr visible⟩
  induction xs with
  | nil => exact .nil _
  | cons a xs ih =>
    apply Execution.cons (t := ())
    · have ha := visible a (by simp)
      intro absent
      simp [external, loops, absent] at ha
    · exact ih (fun b hb => visible b (by simp [hb]))

/-- The environment can supply tick. The source has a genuine grant output
and agrees on both property roles, yet its one-input trace violates safety. -/
theorem open_input_violation :
    (grants true).IsSafety ∧ (grants true).Preserves (source .input) ∧
    (grants true).sig.Matches (source .input) ∧ ¬ (source .input).IsClosed ∧
    IsTrace (source .input) (Word.ofList [.tick]) ∧
    ¬ (grants true).accepts ((Word.ofList [.tick]).filter (grants true).sig.external) := by
  refine ⟨grants_safe _, source_preserves _ _ (fun _ => rfl), ?_, fun h => h .tick rfl, ?_, ?_⟩
  · constructor <;> intro a <;> cases a <;> decide
  · apply visible_trace
    intro a ha
    obtain rfl := List.mem_singleton.mp ha
    rfl
  · rw [Word.filter_ofList]
    exact fun accepted => Bool.noConfusion (accepted 0 .tick rfl)

def oneGrant : Nat → Action
  | 0 => .grant
  | _+1 => .tick

private theorem oneGrant_trace : IsTrace (source .output) (Word.ofStream oneGrant) := by
  let r : Path Unit Action := ⟨(), Word.ofStream fun n => (oneGrant n, ())⟩
  refine ⟨r, ⟨trivial, ?_⟩, ?_⟩
  · intro n a t he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
    cases n <;> simp [oneGrant, source, loops]
  · unfold Path.observable Path.actions Word.filter
    rw [Word.filterMap_filterMap]
    apply Word.filterMap_ofStream
    intro n
    cases n <;> rfl

private theorem closed_source {tickRole : Role} (h : tickRole ≠ .input) : (source tickRole).IsClosed := by
  intro a
  cases a <;> simp [source, loops, h]

/-- Tick is an output outside the property. The infinite ordinary trace
projects to one grant, and the unprojected word is rejected at position one. -/
theorem proper_subset_projection :
    (source .output).IsClosed ∧ (grants false).Preserves (source .output) ∧
    (∀ a, (grants false).sig.external a = true → external (source .output) a = true) ∧
    (grants false).sig.external ≠ external (source .output) ∧
    IsTrace (source .output) (Word.ofStream oneGrant) ∧
    (Word.ofStream oneGrant).filter (grants false).sig.external = Word.ofList [.grant] ∧
    (grants false).accepts ((Word.ofStream oneGrant).filter (grants false).sig.external) ∧
    ¬ (grants false).accepts (Word.ofStream oneGrant) := by
  have closed := closed_source (tickRole := .output) (by decide)
  have pres := source_preserves false .output (by decide)
  have sub (a : Action) : (grants false).sig.external a = true → external (source .output) a = true := by
    cases a <;> decide
  refine ⟨closed, pres, sub, fun eq => Bool.noConfusion (congrFun eq .tick), oneGrant_trace, ?_,
    TraceProperty.accepts_filter_of_preserves (grants_safe _) pres closed sub oneGrant_trace,
    fun accepted => Bool.noConfusion (accepted 1 .tick rfl)⟩
  let ticks := Word.ofStream fun _ => Action.tick
  have split : Word.ofStream oneGrant = Word.cons .grant ticks := by
    apply Word.ext
    funext n
    cases n <;> rfl
  have quiet : ticks.filterMap (Option.guard (grants false).sig.external) = Word.ofList [] :=
    Word.filterMap_eq_nil _ _ (fun _ => rfl)
  rw [split, Word.filter, Word.filterMap_cons]
  exact congrArg (Word.cons .grant) quiet |>.trans (Word.ofList_cons ..).symm

/-- The same test also applies with a foreign history letter and an output
invisible to the property. Its automaton projection executes grant then tick. -/
theorem ambient_history_unobserved_output :
    (grants false).accepts ((Word.ofList [.foreign, .grant, .tick]).filter (grants false).sig.external) := by
  apply (source_preserves false .output (by decide)).nextOutput [.foreign, .grant] .tick
  · intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> decide
  · rfl
  · rw [Word.filter_ofList]
    exact (Word.over_ofList_iff ..).2 (by decide)
  · rw [Word.filter_ofList]
    apply visible_trace
    decide

/-- Making tick absent from the source gives equality of the action sets. -/
theorem equal_alphabet_inclusion {w} (tr : IsTrace (source .absent) w) : (grants false).accepts w := by
  apply TraceProperty.accepts_of_preserves (grants_safe _) (source_preserves false .absent (by decide))
    (closed_source (by decide)) _ tr
  funext a
  cases a <;> rfl

/-- Both components see grant. Its sender owns the output and its listener
receives it as an input. Housekeeping belongs only to the sender. -/
def component : Bool → Automaton Unit Action
  | false => source .input
  | true => loops fun | .grant => .input | _ => .absent

private theorem compatible : FamilyCompatible component where
  pairwise := by
    intro i j ne a
    cases i <;> cases j <;> cases a <;> first | exact (ne rfl).elim | decide
  finite_participation a := by
    refine ⟨[false, true].filter (fun i => signature (component i) a), fun i => ?_⟩
    cases i <;> simp [signature]

theorem shared_grant_product : (grants true).Preserves (familyProduct component compatible) := by
  apply TraceProperty.preserves_familyProduct
  intro i
  cases i with
  | false => exact source_preserves true .input (fun _ => rfl)
  | true =>
    constructor
    · intro a _; cases a <;> decide
    · intro a _; cases a <;> decide
    · intro _ a _ output; cases a <;> contradiction

-- The complete chain works for an arbitrary index type.
example {ι Act : Type} {S : ι → Type} {A : (i : ι) → Automaton (S i) Act}
    {P : TraceProperty Act} (h : FamilyCompatible A) (safe : P.IsSafety)
    (pres : ∀ i, P.Preserves (A i)) (closed : (familyProduct A h).IsClosed)
    {w} (tr : IsTrace (familyProduct A h) w)
    (eq : P.sig.external = external (familyProduct A h)) : P.accepts w :=
  ((TraceProperty.family_safety_preservation h safe pres).2 closed tr).2 eq

def interfaceWords : TraceProperty Action where
  sig := (grants true).sig
  accepts w := w.Over (grants true).sig.external
  accepts_over := id

/-- Every projected word is accepted, so the next-output language test holds
for both sources. Each source fails a different signature condition on tick. -/
theorem independent_signature_conditions :
    (∀ w : Word Action, interfaceWords.accepts (w.filter interfaceWords.sig.external)) ∧
    interfaceWords.sig.external = external (source .output) ∧
    (∀ a, interfaceWords.sig.external a = true → (source .output).role a ≠ .internal) ∧
    ¬ interfaceWords.Preserves (source .output) ∧
    (∀ a, interfaceWords.sig.role a = .input → (source .internal).role a ≠ .output) ∧
    ¬ interfaceWords.Preserves (source .internal) := by
  exact ⟨fun w => w.over_filter _, funext (fun a => by cases a <;> rfl),
    fun a => by cases a <;> decide, fun p => p.excludesOutput .tick rfl rfl,
    fun a => by cases a <;> decide, fun p => p.excludesInternal .tick rfl rfl⟩

#print axioms Automaton.IsClosed
#print axioms TraceProperty.Preserves
#print axioms TraceProperty.Preserves.excludesInternal
#print axioms TraceProperty.Preserves.excludesOutput
#print axioms TraceProperty.Preserves.nextOutput
#print axioms TraceProperty.preserves_familyProduct
#print axioms TraceProperty.accepts_filter_of_preserves
#print axioms TraceProperty.accepts_of_preserves
#print axioms TraceProperty.family_safety_preservation
#print axioms grants_safe
#print axioms open_input_violation
#print axioms proper_subset_projection
#print axioms ambient_history_unobserved_output
#print axioms equal_alphabet_inclusion
#print axioms shared_grant_product
#print axioms independent_signature_conditions

end IOASafetyPreservationChecks
