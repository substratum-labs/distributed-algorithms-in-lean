import DistributedAlgorithms.IOA.TracePropertyPrefix
import DistributedAlgorithms.IOA.FairProjection

/-! Trace properties, safety and liveness (Lynch, *Distributed Algorithms*,
§§8.4–8.5.3, pp. 215–220). Satisfaction in §8.5.2 compares external signatures.
Theorem 8.8 concerns the language of a property independently of any automaton. -/
namespace DistributedAlgorithms.IOA

/-- Each ambient action is an input, an output, or absent from the property. -/
structure ExternalSignature (Act : Type) where
  role : Act → Role
  noInternal : ∀ a, role a ≠ .internal

def ExternalSignature.external (sig : ExternalSignature Act) (a : Act) : Bool :=
  sig.role a == .input || sig.role a == .output

/-- An automaton may also have internal actions. Each input and each output
must have the same role in the property and the automaton. -/
def ExternalSignature.Matches (sig : ExternalSignature Act) (A : Automaton S Act) : Prop :=
  (∀ a, sig.role a = .input ↔ A.role a = .input) ∧
  (∀ a, sig.role a = .output ↔ A.role a = .output)

/-- The language consists of words over the property's own external signature. -/
structure TraceProperty (Act : Type) where
  sig : ExternalSignature Act
  accepts : Word Act → Prop
  accepts_over : ∀ {w}, accepts w → w.Over sig.external

namespace TraceProperty

/-- Satisfaction for all traces (§8.5.2). -/
def Satisfies (P : TraceProperty Act) (A : Automaton S Act) : Prop :=
  P.sig.Matches A ∧ ∀ w, IsTrace A w → P.accepts w

/-- Satisfaction for fair traces (§8.5.2), relative to the given task partition. -/
def FairSatisfies (P : TraceProperty Act) {A : Automaton S Act} (tasks : TaskPartition A) : Prop :=
  P.sig.Matches A ∧ ∀ w, IsFairTrace tasks w → P.accepts w

/-- The language contains a word, contains every finite prefix of any member,
and contains the limit of each increasing chain of finite members. -/
structure IsSafety (P : TraceProperty Act) : Prop where
  nonempty : ∃ w, P.accepts w
  prefixClosed : ∀ {xs w}, P.accepts w → Word.ofList xs ≤ w → P.accepts (Word.ofList xs)
  limitClosed : ∀ (xs : Nat → List Act), Monotone (fun n => Word.ofList (xs n)) →
    (∀ n, P.accepts (Word.ofList (xs n))) →
    ∀ {w}, IsLUB (Set.range (fun n => Word.ofList (xs n))) w → P.accepts w

/-- Every finite admissible word extends to a member. The extension may be the word itself. -/
def IsLive (P : TraceProperty Act) : Prop :=
  ∀ xs, (Word.ofList xs).Over P.sig.external → ∃ w, P.accepts w ∧ Word.ofList xs ≤ w

variable {P : TraceProperty Act}

/-- Take a live extension and keep its original finite prefix. -/
theorem accepts_ofList (safe : P.IsSafety) (live : P.IsLive) (xs : List Act)
    (over : (Word.ofList xs).Over P.sig.external) : P.accepts (Word.ofList xs) := by
  obtain ⟨w, accepted, pre⟩ := live xs over
  exact safe.prefixClosed accepted pre

/-- The increasing finite cuts of the given stream are accepted and have this stream as limit. -/
theorem accepts_ofStream (safe : P.IsSafety) (live : P.IsLive) (f : Nat → Act)
    (over : (Word.ofStream f).Over P.sig.external) : P.accepts (Word.ofStream f) := by
  let w := Word.ofStream f
  have limit := w.isLUB_finiteCuts
  apply safe.limitClosed w.finiteCut w.finiteCut_mono _ limit
  intro n
  exact accepts_ofList safe live _ (Word.over_of_prefix (limit.1 (Set.mem_range_self n)) over)

/-- Lynch, Theorem 8.8. Safety and liveness together give exactly all finite and
infinite words over the external signature, for every word of the ambient action type. -/
theorem accepts_iff_over_of_safety_liveness (safe : P.IsSafety) (live : P.IsLive) (w : Word Act) :
    P.accepts w ↔ w.Over P.sig.external := by
  refine ⟨P.accepts_over, fun over => ?_⟩
  rcases w.eq_ofList_or_ofStream with ⟨xs, rfl⟩ | ⟨f, rfl⟩
  · exact accepts_ofList safe live xs over
  · exact accepts_ofStream safe live f over

end TraceProperty
end DistributedAlgorithms.IOA
