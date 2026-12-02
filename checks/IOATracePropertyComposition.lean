import DistributedAlgorithms.IOA.TracePropertyComposition

open DistributedAlgorithms.IOA

namespace IOATracePropertyCompositionChecks

inductive Node where
  | sender | receiver
  deriving DecidableEq

instance : Countable Node :=
  ⟨⟨fun | .sender => 0 | .receiver => 1, by intro i j eq; cases i <;> cases j <;> simp_all⟩⟩

inductive Action where
  | send | tick | housekeeping | foreign
  deriving DecidableEq

def sig (i : Node) : ExternalSignature Action where
  role a := match i, a with
    | .sender, .send => .output
    | .receiver, .send | .receiver, .tick => .input
    | _, _ => .absent
  noInternal := by intro a; cases i <;> cases a <;> decide

private def machineRole (i : Node) (a : Action) : Role :=
  if i = .receiver ∧ a = .housekeeping then .internal else (sig i).role a

def machine (i : Node) : Automaton Unit Action where
  role := machineRole i
  initial _ := True
  step _ a _ := machineRole i a ≠ .absent
  initialized := ⟨(), trivial⟩
  step_labeled := id
  input_enabled := fun _ _ input => ⟨(), by simp [input]⟩

private theorem compatible : FamilyCompatible machine where
  pairwise := by
    intro i j ne a
    cases i <;> cases j <;> cases a <;> first | exact (ne rfl).elim | decide
  finite_participation a := by
    refine ⟨[.sender, .receiver].filter (fun i => signature (machine i) a), fun i => ?_⟩
    cases i <;> simp [signature]

private theorem roles (i : Node) : (sig i).Matches (machine i) := by
  constructor <;> intro a <;> cases i <;> cases a <;> decide

private theorem propertyCompatible : ExternalSignature.FamilyCompatible sig :=
  ExternalSignature.familyCompatible_of_matches compatible roles

private def sendInput : ExternalSignature Action where
  role a := if a = .send then .input else .absent
  noInternal := by intro a; cases a <;> decide

/-- Reclassifying send preserves every visible letter and breaks local matching. -/
theorem same_alphabet_wrong_role :
    sendInput.external = external (machine .sender) ∧ ¬ sendInput.Matches (machine .sender) := by
  refine ⟨funext (fun a => ?_), fun m => Role.noConfusion ((m.1 .send).1 rfl)⟩
  cases a <;> rfl

/-- Output ownership and finite participation are separate requirements. -/
theorem duplicate_outputs_incompatible :
    ¬ ExternalSignature.FamilyCompatible (fun _ : Bool => sig .sender) :=
  fun h => h.disjoint_outputs false true (by decide) .send rfl rfl

theorem infinitely_shared_input_incompatible :
    ¬ ExternalSignature.FamilyCompatible (fun _ : Nat => sig .receiver) := by
  intro h
  obtain ⟨xs, mem⟩ := h.finite_participation .tick
  have ne := List.ne_nil_of_mem ((mem 0).2 rfl)
  exact Nat.not_succ_le_self _ (List.le_max_of_mem ((mem (xs.max ne + 1)).2 rfl))

def interfaceWords (i : Node) : TraceProperty Action where
  sig := sig i
  accepts w := w.Over (sig i).external
  accepts_over := id

noncomputable abbrev network := familyProduct machine compatible
noncomputable abbrev networkWords := TraceProperty.product interfaceWords propertyCompatible

private theorem exists_node (p : Node → Prop) : (∃ i, p i) ↔ p .sender ∨ p .receiver := by
  constructor
  · rintro ⟨i, hi⟩
    cases i with
    | sender => exact Or.inl hi
    | receiver => exact Or.inr hi
  · rintro (hs | hr)
    · exact ⟨.sender, hs⟩
    · exact ⟨.receiver, hr⟩

theorem product_roles (a : Action) : networkWords.sig.role a =
    match a with
    | .send => .output
    | .tick => .input
    | .housekeeping | .foreign => .absent := by
  cases a <;> simp [networkWords, TraceProperty.product, ExternalSignature.product,
    exists_node, interfaceWords, sig]

theorem shared_send_roles :
    (sig .sender).role .send = .output ∧ (sig .receiver).role .send = .input ∧
      networkWords.sig.role .send = .output :=
  ⟨rfl, rfl, product_roles .send⟩

/-- Both restrictions accept the empty word they see. The ambient singleton
fails exactly the product alphabet condition. -/
theorem foreign_erased_and_rejected :
    (∀ i, (Word.ofList [.foreign]).filter (sig i).external = Word.ofList [] ∧
      (interfaceWords i).accepts ((Word.ofList [.foreign]).filter (sig i).external)) ∧
    ¬ networkWords.accepts (Word.ofList [.foreign]) := by
  refine ⟨fun i => ⟨?_, (Word.ofList [Action.foreign]).over_filter (sig i).external⟩, ?_⟩
  · rw [Word.filter_ofList]
    cases i <;> rfl
  · intro accepted
    have visible := networkWords.accepts_over accepted 0 .foreign rfl
    simp [ExternalSignature.external, product_roles] at visible

theorem all_traces : networkWords.Satisfies network := by
  apply TraceProperty.satisfies_product (P := interfaceWords) compatible
  intro i
  refine ⟨roles i, ?_⟩
  rintro _ ⟨r, _, rfl⟩
  change (r.observable (machine i)).Over (sig i).external
  rw [(roles i).external_eq]
  exact r.actions.over_filter _

def observed : Nat → Action
  | 0 => .send
  | _+1 => .tick

private theorem network_step {a : Action} (present : network.role a ≠ .absent)
    (s t : Node → Unit) : network.step s a t := by
  refine ⟨present, fun i => ?_⟩
  unfold Participates
  split
  · exact Subsingleton.elim ..
  · assumption

/-- The execution starts with receiver housekeeping, sends once, then ticks
forever. Housekeeping disappears before the observable word is projected. -/
theorem one_send_trace : IsTrace network (Word.ofStream observed) := by
  let s : Node → Unit := fun _ => ()
  let r : Path (Node → Unit) Action :=
    ⟨s, Word.cons (.housekeeping, s) (Word.ofStream fun n => (observed n, s))⟩
  have hidden : network.role .housekeeping = .internal :=
    familyRole_of_participant machine compatible .receiver .housekeeping
  have visible (n : Nat) : external network (observed n) = true := by
    rw [← all_traces.1.external_eq]
    cases n <;> simp [observed, ExternalSignature.external, product_roles]
  refine ⟨r, ⟨fun _ => trivial, ?_⟩, ?_⟩
  · intro n a t he
    cases n with
    | zero =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
      exact network_step (by rw [hidden]; decide) _ _
    | succ n =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
      apply network_step
      intro absent
      have vis := visible n
      simp [external, absent] at vis
  · unfold Path.observable Path.actions Word.filter
    rw [Word.filterMap_filterMap]
    simp only [r, Word.filterMap_cons, Option.bind]
    have erased : Option.guard (external network) Action.housekeeping = none := by
      simp [Option.guard, external, hidden]
    rw [erased]
    apply Word.filterMap_ofStream
    intro n
    simp [Option.guard, visible]

theorem sender_sees_one_send :
    (Word.ofStream observed).filter (sig .sender).external = Word.ofList [.send] := by
  let ticks := Word.ofStream fun _ => Action.tick
  have first : Word.ofStream observed = Word.cons .send ticks := by
    apply Word.ext
    funext n
    cases n <;> rfl
  have tail : ticks.filterMap (Option.guard (sig .sender).external) = Word.ofList [] :=
    Word.filterMap_eq_nil _ _ (fun _ => rfl)
  rw [first, Word.filter, Word.filterMap_cons]
  simp only [tail, Word.ofList_cons]
  rfl

/-- Each machine has one always-enabled task. The sender controls send and
the receiver controls housekeeping. -/
def controlled : Node → Action | .sender => .send | .receiver => .housekeeping

def tasks (i : Node) : TaskPartition (machine i) where
  Task := Unit
  member _ a := a = controlled i
  nonempty _ := ⟨_, rfl⟩
  covers a := by
    cases i <;> cases a <;> simp [LocallyControlled, machine, machineRole, sig, controlled]
  disjoint := fun _ _ => Subsingleton.elim ..

/-- The sender requires an infinite word over its one-letter alphabet. -/
def progress (i : Node) : TraceProperty Action where
  sig := sig i
  accepts w := w.Over (sig i).external ∧ (i = .sender → ∃ f, w = Word.ofStream f)
  accepts_over := And.left

noncomputable abbrev networkProgress := TraceProperty.product progress propertyCompatible

private theorem local_progress (i : Node) : (progress i).FairSatisfies (tasks i) := by
  refine ⟨roles i, ?_⟩
  rintro _ ⟨r, run, rfl⟩
  refine ⟨?_, ?_⟩
  · rw [(roles i).external_eq]
    exact r.actions.over_filter _
  · rintro rfl
    have enabled (s : Unit) : (tasks .sender).Enabled () s :=
      ⟨.send, (), rfl, fun impossible => Role.noConfusion impossible⟩
    have often := (run.2 ()).resolve_right (fun disabled => by
      obtain ⟨_, _, off⟩ := disabled 0
      exact off (enabled _))
    unfold Path.observable Path.actions Word.filter
    rw [Word.filterMap_filterMap]
    apply Word.filterMap_infinite_of_cofinal
    intro n
    obtain ⟨m, le, a, t, he, member⟩ := often n
    have send : a = .send := member
    subst a
    exact ⟨m, le, by rw [he]; rfl⟩

/-- Every fair product trace meets the progress requirement. The ordinary
one-send trace fails it at position one of the sender's projected word. -/
theorem fair_progress_only :
    networkProgress.FairSatisfies (familyTaskPartition compatible tasks) ∧
      ¬ networkProgress.accepts (Word.ofStream observed) ∧ ¬ networkProgress.Satisfies network := by
  have rejected : ¬ networkProgress.accepts (Word.ofStream observed) := by
    intro accepted
    have sender := accepted.2 Node.sender
    change (progress .sender).accepts ((Word.ofStream observed).filter (sig .sender).external) at sender
    rw [sender_sees_one_send] at sender
    obtain ⟨f, eq⟩ := sender.2 rfl
    have impossible := congrArg (fun w : Word Action => w.get? 1) eq
    contradiction
  exact ⟨TraceProperty.fairSatisfies_product compatible tasks local_progress, rejected,
    fun sat => rejected (sat.2 _ one_send_trace)⟩

#print axioms ExternalSignature.Matches.external_eq
#print axioms ExternalSignature.familyCompatible_of_matches
#print axioms ExternalSignature.product
#print axioms ExternalSignature.product_output_iff
#print axioms ExternalSignature.product_input_iff
#print axioms ExternalSignature.product_matches
#print axioms Word.over_filter
#print axioms TraceProperty.product
#print axioms TraceProperty.product_accepts_iff
#print axioms TraceProperty.product_accepts_iff_of_over
#print axioms TraceProperty.satisfies_product
#print axioms TraceProperty.fairSatisfies_product
#print axioms same_alphabet_wrong_role
#print axioms duplicate_outputs_incompatible
#print axioms infinitely_shared_input_incompatible
#print axioms product_roles
#print axioms shared_send_roles
#print axioms foreign_erased_and_rejected
#print axioms all_traces
#print axioms one_send_trace
#print axioms sender_sees_one_send
#print axioms fair_progress_only

end IOATracePropertyCompositionChecks
