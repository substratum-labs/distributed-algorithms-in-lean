import DistributedAlgorithms.IOA.AsyncHybridBFSParentUpdates
import DistributedAlgorithms.IOA.FairExtension
import DistributedAlgorithms.IOA.AsyncHybridBFSControlLiveness

namespace DistributedAlgorithms.HybridBFS

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {b : Block}
variable {old : Node → Option Nat} {parents : Node → Option Edge}
variable {r : Path (Control.Config Node Edge) (Control.Act Node Edge)}

def Registration.startConfig (G : Wiring Node Edge) (parents : Node → Option Edge)
    (registered : Edge → Bool) : Registration.Config Node Edge
  | .inl i => Registration.initial G parents registered i
  | .inr _ => []

private theorem Registration.startConfig_initial (registered : Edge → Bool) :
    (Registration.network G parents registered).initial (Registration.startConfig G parents registered) := by
  intro component
  cases component <;> rfl

/-- Replay the parent changes of a real search prefix as actual local
registration choices. At each change the acting process chooses its
new incoming port. The registration sender can defer its FIFO sends
until after this finite prefix. -/
theorem registration_inputs_from_actual_prefix
    (run : r.IsExecution (Control.network G root b old parents)) (registered : Edge → Bool) (n : Nat) :
    ∃ q labels, Execution (Registration.network G parents registered)
      (Registration.startConfig G parents registered) labels q ∧
      ∀ i, (Registration.node q i).parent = reportParents (r.stateAt n) i := by
  induction n with
  | zero =>
    refine ⟨Registration.startConfig G parents registered,[],.nil _,?_⟩
    intro i
    have init : Control.node (r.stateAt 0) i = Control.makeInitial old parents i := run.1 (.inl i)
    unfold reportParents
    rw [init]
    rfl
  | succ n ih =>
    obtain ⟨q,labels,placed,recorded⟩ := ih
    cases hit : r.events.get? n with
    | none =>
      exact ⟨q,labels,placed,fun i => by simpa [Path.stateAt,hit] using recorded i⟩
    | some event =>
      obtain ⟨a,t⟩ := event
      have step := run.2 _ _ _ hit
      rw [Path.poststate hit]
      let i := Control.actor G a
      by_cases correction : reportParents t i ≠ reportParents (r.stateAt n) i
      · obtain ⟨e,_,_,target,parent⟩ := Control.actual_parent_correction step correction
        let next := Registration.chooseState G q i (some e)
        have choice : (Registration.network G parents registered).step q (.invoke i (some e)) next :=
          Registration.actual_choice_step q i (some e)
        refine ⟨next,labels++[.invoke i (some e)],placed.snoc choice,?_⟩
        intro j
        by_cases here : j = i
        · subst j
          change (if i = i then Registration.changeParent G i (some e) (Registration.node q i)
            else Registration.node q i).parent = reportParents t i
          rw [ite_eq_left rfl,parent]
          exact Registration.selected_parent i (some e) (Registration.node q i)
            (fun different equality => (Option.some.inj equality) ▸ target)
        · have stable := Control.other_endpoint step (Ne.symm here)
          change (if j = i then Registration.changeParent G j (some e) (Registration.node q j)
            else Registration.node q j).parent = reportParents t j
          rw [ite_eq_right here]
          simpa [reportParents,stable] using recorded j
      · refine ⟨q,labels,placed,?_⟩
        intro j
        by_cases here : j = i
        · subst j
          exact (recorded i).trans (Classical.byContradiction correction).symm
        · have stable := Control.other_endpoint step (Ne.symm here)
          simpa [reportParents,stable] using recorded j

private theorem Registration.invoke_is_input (registered : Edge → Bool) (i : Node) (choice : Option Edge) :
    (Registration.network G parents registered).role (.invoke i choice) = .input := by
  change familyRole (PointToPoint.family (Registration.endpoints G parents registered)) (.invoke i choice) = .input
  classical
  unfold familyRole
  have endpointRoles (component : PointToPoint.Component Node Edge) :
      (PointToPoint.family (Registration.endpoints G parents registered) component).role (.invoke i choice) =
        if component = .inl i then .input else .absent := by
    rw [PointToPoint.family_role]
    simp [PointToPoint.role,PointToPoint.control,PointToPoint.listener,eq_comm]
  have noOutput : ¬ ∃ c, (PointToPoint.family (Registration.endpoints G parents registered) c).role
      (.invoke i choice) = .output := by
    rintro ⟨component,bad⟩
    rw [endpointRoles] at bad
    split at bad <;> contradiction
  have noInternal : ¬ ∃ c, (PointToPoint.family (Registration.endpoints G parents registered) c).role
      (.invoke i choice) = .internal := by
    rintro ⟨component,bad⟩
    rw [endpointRoles] at bad
    split at bad <;> contradiction
  have presence : ∃ c, (PointToPoint.family (Registration.endpoints G parents registered) c).role
      (.invoke i choice) = .input := ⟨.inl i,by simp [endpointRoles]⟩
  simp [noOutput,noInternal,presence]

private theorem Registration.no_invoke_without_inputs
    {registered : Edge → Bool} {q : Path (Registration.Config Node Edge) (Registration.Act Node Edge)}
    (noInput : q.inputs (Registration.network G parents registered) = Word.ofList []) (k : Nat) (i : Node)
    (choice : Option Edge) (u : Registration.Config Node Edge) :
    q.events.get? k ≠ some (.invoke i choice,u) := by
  intro hit
  let keep : Registration.Act Node Edge → Option (Registration.Act Node Edge) :=
    Option.guard (inputRole (Registration.network G parents registered))
  have acts := Word.filterMap_at_count q.events (fun event => some event.1)
    (show (q.events.get? k).bind (fun event => some event.1) = some (.invoke i choice) by simp [hit])
  change q.actions.get? _ = some (.invoke i choice) at acts
  have kept : (q.actions.get? (q.events.count (fun event => some event.1) k)).bind keep =
      some (.invoke i choice) := by
    rw [acts]
    simp [keep,inputRole,Registration.invoke_is_input]
  have occur := Word.filterMap_at_count q.actions keep kept
  change (q.inputs (Registration.network G parents registered)).get? _ = some (.invoke i choice) at occur
  simp [noInput,Word.ofList] at occur

private theorem Registration.parent_fixed_without_choice
    {registered : Edge → Bool} {q : Path (Registration.Config Node Edge) (Registration.Act Node Edge)}
    (run : q.IsExecution (Registration.network G parents registered)) (cut : Nat)
    (noChoices : ∀ k ≥ cut, ∀ i p t, q.events.get? k ≠ some (.invoke i p,t)) (k : Nat) (after : cut ≤ k) (i : Node) :
    (Registration.node (q.stateAt k) i).parent = (Registration.node (q.stateAt cut) i).parent := by
  induction after with
  | refl => rfl
  | @step n earlier ih =>
    cases hit : q.events.get? n with
    | none => simpa [Path.stateAt,hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      have move := run.2 _ _ _ hit
      rw [Path.poststate hit]
      have equality : (Registration.node t i).parent = (Registration.node (q.stateAt n) i).parent := by
        by_cases here : Registration.actor G a = i
        · subst i
          have localMove := Registration.actor_step move
          cases a with
          | invoke j p => exact (noChoices n earlier j p t hit).elim
          | respond _ x | internal _ x => exact x.elim
          | stop j =>
            obtain ⟨_,post⟩ := localMove
            rw [post]
          | receive e m =>
            obtain ⟨_,post⟩ := localMove
            rw [post]
            rfl
          | send d m =>
            obtain ⟨_,_,_,post⟩ := localMove
            rw [post]
        · rw [Registration.other_node move here]
      exact equality.trans ih

variable [Fintype Edge] [Countable Node] [Countable Edge]

/-- A replay of real parent choices followed by a fair registration
suffix yields actual reciprocal child flags for exactly those choices. -/
theorem register_actual_prefix
    (run : r.IsExecution (Control.network G root b old parents)) (n : Nat)
    (registered : Edge → Bool) (initially : ∀ e, registered e = decide (parents (G.target e) = some e)) :
    ∃ (q : Path (Registration.Config Node Edge) (Registration.Act Node Edge)) (k : Nat),
      q.IsFairExecution (Registration.tasks (G := G) (oldParent := parents) (registered := registered)) ∧
      (∀ i, (Registration.node (q.stateAt k) i).parent = reportParents (r.stateAt n) i) ∧
      ∀ e, (Registration.node (q.stateAt k) (G.source e)).children e = true ↔
        reportParents (r.stateAt n) (G.target e) = some e := by
  obtain ⟨last,labels,prefixRun,recorded⟩ := registration_inputs_from_actual_prefix run registered n
  obtain ⟨events,_,legal,lastEq⟩ := prefixRun.exists_path
  let p := Path.ofList (Registration.startConfig G parents registered) events
  have runPrefix : p.IsExecution (Registration.network G parents registered) :=
    ⟨Registration.startConfig_initial registered,legal⟩
  have emptyInput : InputWord (Registration.network G parents registered) (Word.ofList []) := by
    intro k a event
    simp [Word.ofList] at event
  obtain ⟨suffix,q,joined,inputs⟩ := fair_execution_extension_with_inputs
    (Registration.tasks (G := G) (oldParent := parents) (registered := registered)) runPrefix
    (show p.events = Word.ofList events from rfl) emptyInput
  have noChoices (k : Nat) (after : events.length ≤ k) (i : Node) (choice : Option Edge)
      (u : Registration.Config Node Edge) :
      q.events.get? k ≠ some (.invoke i choice,u) := by
    have absent := Registration.no_invoke_without_inputs inputs (k-events.length) i choice u
    intro hit
    rw [joined.path_eq] at hit
    rw [← Nat.add_sub_of_le after] at hit
    change (Word.prepend events suffix.events).get? (events.length+(k-events.length)) =
      some (.invoke i choice,u) at hit
    rw [Word.prepend_get?_add] at hit
    exact absent hit
  obtain ⟨k,after,drained⟩ := Registration.fair_registration_drains joined.execution events.length noChoices
  have finish : q.stateAt events.length = last := joined.boundary.trans (joined.suffix_start.trans lastEq)
  have still (i : Node) : (Registration.node (q.stateAt k) i).parent = reportParents (r.stateAt n) i := by
    rw [Registration.parent_fixed_without_choice joined.execution.1 events.length noChoices k after i,finish]
    exact recorded i
  refine ⟨q,k,joined.execution,still,?_⟩
  intro e
  rw [← still]
  exact Registration.drained_registrations_are_reciprocal joined.execution.1 initially drained e

/-- A fair search block followed by a fair replay of its local parent
changes supplies a usable next snapshot. The replay execution is a
separate registration layer. -/
theorem fair_block_and_registration_supply_next_snapshot
    [Fintype Node]
    (fair : r.IsFairExecution (Control.tasks G root b old parents)) (live : Control.NoStops r)
    (oldExact : ∀ i d, old i = some d ↔ d ≤ b.base ∧ i ∈ LayeredBFS.frontier G root d)
    (oldParents : Control.OldParentsCorrect G old parents)
    (registered : Edge → Bool) (initially : ∀ e, registered e = decide (parents (G.target e) = some e)) :
    ∃ (n : Nat) (t : Control.Config Node Edge) (q : Path (Registration.Config Node Edge) (Registration.Act Node Edge)) (k : Nat),
      r.events.get? n = some (.respond root (),t) ∧
      q.IsFairExecution (Registration.tasks (G := G) (oldParent := parents) (registered := registered)) ∧
      (∀ j d, reportLabels (r.stateAt n) j = some d ↔ d ≤ b.limit ∧ j ∈ LayeredBFS.frontier G root d) ∧
      Control.OldParentsCorrect G (reportLabels (r.stateAt n)) (reportParents (r.stateAt n)) ∧
      (∀ j, (Registration.node (q.stateAt k) j).parent = reportParents (r.stateAt n) j) ∧
      ∀ e, (Registration.node (q.stateAt k) (G.source e)).children e = true ↔
        reportParents (r.stateAt n) (G.target e) = some e := by
  obtain ⟨n,t,report⟩ := Control.fair_controller_reports fair live
    (fun i d installed => ((oldExact i d).mp installed).1)
  obtain ⟨q,k,regFair,registeredParents,childFlags⟩ := register_actual_prefix fair.1 n registered initially
  have exact := (Control.actual_report_exact_with_parents fair.1 live oldExact oldParents report).2.1
  have valid := Control.report_builds_next_parents fair.1 live oldExact oldParents report
  exact ⟨n,t,q,k,report,regFair,exact,valid,registeredParents,childFlags⟩

end DistributedAlgorithms.HybridBFS
