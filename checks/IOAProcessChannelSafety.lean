import DistributedAlgorithms.IOA.ProcessChannelSafety

namespace DistributedAlgorithms.IOA.ProcessChannelSafety.Checks

private abbrev A := Action Bool Bool Unit Bool
private def edge : DecisionNetwork.Channel Bool := ⟨(false,true), by decide⟩
private def result (_ : Bool → Bool) := true
private def x : Bool ⊕ Unit := .inl false
private def y : Bool ⊕ Unit := .inl true

/-- Both messages were sent and the counts fit, but the second is received first. -/
theorem out_of_order :
    ¬ IsTrace (network result) (Word.ofList
      ([.init false false, .send edge x, .init false true, .send edge y, .receive edge y] : List A)) := by
  intro tr
  have bad := (trace_safety tr).2.1 edge _ le_rfl
  change [y] <+: [x, y] at bad
  have pre := (Word.ofList_le_ofList_iff ..).2 bad
  have wrong := pre (i := 0) (a := y) rfl
  cases wrong

/-- The complete message lists agree. The first cut already receives from an empty FIFO. -/
theorem future_send :
    let m : Bool ⊕ Unit := .inr ()
    let xs : List A := [.receive edge m, .send edge m]
    xs.filterMap (received edge) = xs.filterMap (sent edge) ∧
      ¬ IsTrace (network result) (Word.ofList xs) := by
  refine ⟨rfl, fun tr => ?_⟩
  have pre := (Word.ofList_le_ofList_iff ..).2
    (show [Action.receive edge (.inr ())] <+: ([.receive edge (.inr ()), .send edge (.inr ())] : List A)
      from ⟨_, rfl⟩)
  have bad := (trace_safety tr).2.1 edge _ pre
  have impossible := bad.length_le
  exact Nat.not_succ_le_zero 0 impossible

/-- Another process initializes, then this process decides, then its own input arrives. -/
theorem decision_too_early :
    ¬ IsTrace (network result) (Word.ofList
      ([.init false true, .decide true true, .init true true] : List A)) := by
  intro tr
  obtain ⟨j, before, v, hv⟩ := (trace_safety tr).1 true 1 true rfl
  obtain rfl : j = 0 := by omega
  cases hv

/-- With one process the result can differ from every initialization value. -/
theorem different_decision :
    IsTrace (network (E := Empty) (fun _ : Unit → Bool => true))
      (Word.ofList [.init () false, .decide () true]) := by
  let f := fun _ : Unit → Bool => true
  let s := DecisionNetwork.empty Unit Bool
  let t := s.write ((), ()) false
  have init := merged_step (E := Empty) (f := f) (DecisionNetwork.Step.init (s := s) () false)
  have doneStep := merged_step (E := Empty) (DecisionNetwork.Step.decide (f := f) (s := t)
    () (fun _ => false) (fun | () => rfl))
  apply (isTrace_ofList_iff_finiteTrace ..).2
  refine ⟨_, _, _, empty_initial f, .cons init (.cons doneStep (.nil _)), ?_⟩
  simp [trace, external, network_role, embed, producer, f]

/-- An extra message has a standalone send and receive. Neither process handles it. -/
theorem extra_interface (m : Unit) :
    (network result).role (Action.send edge (.inr m) : A) = .input ∧
    (network result).role (Action.receive edge (.inr m) : A) = .output ∧
    (∀ i, (process result i).role (Action.receive edge (.inr m) : A) = .absent) ∧
    (fifo edge).step [] (Action.send edge (.inr m) : A) [.inr m] ∧
    (fifo edge).step [.inr m] (Action.receive edge (.inr m) : A) [] := by
  exact ⟨by rw [network_role]; rfl, by rw [network_role]; rfl, fun _ => rfl,
    ⟨(.send, .inr m), by simp [port], rfl⟩, ⟨(.receive, .inr m), by simp [port], rfl, rfl⟩⟩

private def extraState (q : List (Bool ⊕ Unit)) : (c : Component Bool) → LocalState Bool Unit c
  | .inl _ => fun _ => none
  | .inr d => if d = edge then q else []

/-- The environment can send the extra label before either process initializes.
The channel alone can then return it to the environment. -/
theorem extra_trace (m : Unit) : IsTrace (network result) (Word.ofList
    ([.send edge (.inr m), .receive edge (.inr m)] : List A)) := by
  have step (q t : List (Bool ⊕ Unit)) (a : A)
      (role : ∀ c, c ≠ Sum.inr edge → (interface c).role a = .absent)
      (st : (fifo edge).step q a t) : (network result).step (extraState q) a (extraState t) := by
    refine ⟨?_, fun c => ?_⟩
    · change (network result).role a ≠ .absent
      rw [network_role]
      split <;> decide
    · by_cases same : c = Sum.inr edge
      · subst c
        change Participates (fifo edge) _ a _
        simpa [Participates, (fifo edge).step_labeled st, extraState] using st
      · rw [Participates, ite_eq_left (by rw [family_role]; exact role _ same)]
        cases c with
        | inl => rfl
        | inr d =>
          have ne : d ≠ edge := fun eq => same (congrArg Sum.inr eq)
          simp [extraState, ne]
          rfl
  have sendStep := step _ _ _ (fun c ne => by simp [interface, producer, listener, Ne.symm ne])
    (extra_interface m).2.2.2.1
  have receiveStep := step _ _ _ (fun c ne => by simp [interface, producer, listener, Ne.symm ne])
    (extra_interface m).2.2.2.2
  apply (isTrace_ofList_iff_finiteTrace ..).2
  refine ⟨_, _, _, ?_, .cons sendStep (.cons receiveStep (.nil _)), ?_⟩
  · intro c
    cases c with
    | inl => rfl
    | inr d =>
      change (if d = edge then [] else []) = ([] : List (Bool ⊕ Unit))
      split <;> rfl
  · simp [trace, external, network_role, producer]

private abbrev Flat := DecisionNetwork.State Bool Bool

private def state : Nat → Flat
  | 0 => DecisionNetwork.empty _ _
  | 1 => (state 0).write (false,false) false
  | 2 => (state 1).enqueue edge false
  | n+3 => (state (n+2)).write (false,false) false

private def event : Nat → DecisionNetwork.Action Bool Bool Bool
  | 1 => .send edge false
  | _ => .init false false

private theorem next (n : Nat) : DecisionNetwork.Step result (state n) (event n) (state (n+1)) := by
  rcases n with _ | _ | n
  · exact .init false false
  · exact .send edge false rfl
  · exact .init false false

private def pending : Word A := Word.prepend [.init false false, .send edge x]
  (Word.ofStream fun _ => .init false false)

/-- The sender enqueues once, then the environment keeps initializing it forever.
The complete send projection is a singleton and the receive projection stays empty. -/
theorem finite_projections_of_infinite_run :
    IsTrace (network result) pending ∧ pending.filterMap (sent edge) = Word.ofList [x] ∧
      pending.filterMap (received edge) = Word.ofList [] := by
  let events n : A × ((c : Component Bool) → LocalState Bool Unit c) :=
    (embed (event n), coordinates (state (n+1)))
  let path : Path _ A := ⟨coordinates (state 0), Word.ofStream events⟩
  constructor
  · refine ⟨path, ⟨empty_initial result, ?_⟩, ?_⟩
    · intro n a t hit
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show events n = (a,t) from Option.some.inj hit)
      have atN : path.stateAt n = coordinates (state n) := by cases n <;> rfl
      rw [atN]
      exact merged_step (next n)
    · have actions : path.actions = Word.ofStream (fun n => (events n).1) :=
        Word.filterMap_ofStream _ _ _ (fun _ => rfl)
      rw [Path.observable, actions, Word.filter, Word.filterMap_ofStream _ _ (fun n => (events n).1)]
      · apply Word.ext
        funext n
        rcases n with _ | _ | n <;> rfl
      · intro n
        simp [Option.guard, external, network_role]
  · have tail (g : A → Option (Bool ⊕ Unit)) (drops : g (.init false false) = none) :
        (Word.ofStream fun _ => Action.init false false).filterMap g = Word.ofList [] :=
      Word.filterMap_eq_nil _ _ (fun _ => drops)
    constructor <;> rw [pending, Word.filterMap_prepend, tail _ rfl]
    · exact (Word.ofList_cons x []).symm
    · rfl

/-- An infinite word occupies every position, so any extension equals that word. -/
example (g : Nat → Bool) (w : Word Bool) (pre : Word.IsPrefix (Word.ofStream g) w) :
    w = Word.ofStream g := Word.ext (funext fun i => pre (i := i) (a := g i) rfl)

#print axioms property_isSafety
#print axioms local_satisfies
#print axioms product_satisfies
#print axioms trace_safety

end DistributedAlgorithms.IOA.ProcessChannelSafety.Checks
