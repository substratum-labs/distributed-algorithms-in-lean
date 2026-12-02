import DistributedAlgorithms.IOA.Projection

open DistributedAlgorithms.IOA

namespace IOAProjectionChecks

inductive Node where
  | sender | receiver | clock | idle
  deriving DecidableEq

inductive Label where
  | send | poll | prepare | tick | ghost
  deriving DecidableEq

abbrev State : Node → Type
  | .sender | .clock => Nat
  | .receiver => Bool
  | .idle => Unit

abbrev Global := (i : Node) → State i

def config (x : Nat) (b : Bool) (c : Nat) : Global
  | .sender => x
  | .receiver => b
  | .clock => c
  | .idle => ()

def role : Node → Label → Role
  | .sender, .send => .output
  | .receiver, .send | .clock, .send => .input
  | .sender, .poll | .receiver, .poll => .input
  | .sender, .prepare | .clock, .tick => .internal
  | _, _ => .absent

def advance : (i : Node) → State i → Label → State i
  | .sender, x, .send | .sender, x, .prepare => x+1
  | .receiver, b, .send => !b
  | .clock, c, .send | .clock, c, .tick => c+1
  | _, s, _ => s

def component (i : Node) : Automaton (State i) Label where
  role := role i
  initial s := s = config 0 false 0 i
  step s a t := role i a ≠ .absent ∧ t = advance i s a
  initialized := ⟨_, rfl⟩
  step_labeled := And.left
  input_enabled := fun s a h => ⟨advance i s a, by simp [h]⟩

theorem compatible : FamilyCompatible component where
  pairwise := by
    intro i j ne a
    cases i <;> cases j <;> cases a <;> simp_all [component, role]
  finite_participation := by
    intro a
    cases a with
    | send => exact ⟨[.sender, .receiver, .clock], fun i => by cases i <;> decide⟩
    | poll => exact ⟨[.sender, .receiver], fun i => by cases i <;> decide⟩
    | prepare => exact ⟨[.sender], fun i => by cases i <;> decide⟩
    | tick => exact ⟨[.clock], fun i => by cases i <;> decide⟩
    | ghost => exact ⟨[], fun i => by cases i <;> decide⟩

noncomputable abbrev network := familyProduct component compatible

private theorem exists_node (p : Node → Prop) :
    (∃ i, p i) ↔ p .sender ∨ p .receiver ∨ p .clock ∨ p .idle := by
  constructor
  · rintro ⟨i, hi⟩
    cases i <;> simp [hi]
  · rintro (h | h | h | h) <;> exact ⟨_, h⟩

theorem roles (a : Label) : network.role a = match a with
    | .send => .output | .poll => .input | .prepare | .tick => .internal | .ghost => .absent := by
  cases a <;> simp [network, familyProduct, familyRole, exists_node, component, role]

example (s t : Global) : ¬ network.step s .ghost t := fun st => st.1 (roles .ghost)

/-- One output reaches both input recipients, with the fourth coordinate absent. -/
theorem send_step (x b c) :
    network.step (config x b c) .send (config (x+1) (!b) (c+1)) := by
  refine ⟨by change network.role .send ≠ _; rw [roles]; decide, ?_⟩
  intro i
  cases i <;> simp [Participates, config, component, role, advance]

/-- The two input recipients both perform their enabled self-loops. -/
theorem poll_step (x b c) : network.step (config x b c) .poll (config x b c) := by
  refine ⟨by change network.role .poll ≠ _; rw [roles]; decide, ?_⟩
  intro i
  cases i <;> simp [Participates, config, component, role, advance]

theorem local_step (x b c) : network.step (config x b c) .prepare (config (x+1) b c) := by
  refine ⟨by change network.role .prepare ≠ _; rw [roles]; decide, ?_⟩
  intro i
  cases i <;> simp [Participates, config, component, role, advance]

theorem tick_step (x b c) : network.step (config x b c) .tick (config x b (c+1)) := by
  refine ⟨by change network.role .tick ≠ _; rw [roles]; decide, ?_⟩
  intro i
  cases i <;> simp [Participates, config, component, role, advance]

/-- An infinite run with silent intervals before, between and after the sender's moves. -/
def schedule : Nat → Label
  | 0 => .tick | 1 => .send | 2 => .tick | 3 => .prepare | 4 => .poll | _+5 => .tick

def boundary : Nat → Global
  | 0 => config 0 false 0
  | 1 => config 0 false 1
  | 2 => config 1 true 2
  | 3 => config 1 true 3
  | 4 => config 2 true 3
  | n+5 => config 2 true (n+3)

def run : Path Global Label :=
  ⟨boundary 0, Word.ofStream (fun n => (schedule n, boundary (n+1)))⟩

theorem initialized : run.IsExecution network := by
  refine ⟨fun _ => rfl, ?_⟩
  intro n a t e
  change some (schedule n, boundary (n+1)) = some (a,t) at e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
  have state : run.stateAt n = boundary n := by cases n <;> rfl
  rw [state]
  match n with
  | 0 => exact tick_step ..
  | 1 => exact send_step ..
  | 2 => exact tick_step ..
  | 3 => exact local_step ..
  | 4 => exact poll_step ..
  | n+5 => exact tick_step ..

private def ticks : Word (Label × Global) :=
  Word.ofStream (fun n => (.tick, config 2 true (n+4)))

private theorem events : run.events =
    Word.cons (.tick, boundary 1) (Word.cons (.send, boundary 2)
      (Word.cons (.tick, boundary 3) (Word.cons (.prepare, boundary 4)
        (Word.cons (.poll, boundary 5) ticks)))) := by
  apply Word.ext
  funext n
  match n with
  | 0 | 1 | 2 | 3 | 4 | _+5 => rfl

noncomputable abbrev projected (i : Node) := run.project (component i) (fun s => s i)

theorem projected_execution (i : Node) : (projected i).IsExecution (component i) :=
  family_execution_projection compatible run initialized i

/-- The internal move and the final input self-loop both survive path projection. -/
theorem sender_events : (projected .sender).events =
    Word.ofList [(.send, 1), (.prepare, 2), (.poll, 2)] := by
  let f := Path.localEvent (component .sender) (fun s : Global => s .sender)
  have suffix : ticks.filterMap f = Word.ofList [] :=
    Word.filterMap_eq_nil _ _ (fun _ => rfl)
  change run.events.filterMap f = _
  rw [events]
  simp only [Word.filterMap_cons, suffix, Word.ofList_cons]
  rfl

/-- Two visible moves, terminal value two, and no event at any subsequent index. -/
theorem sender_boundary :
    (projected .sender).observable (component .sender) = Word.ofList [.send, .poll] ∧
    (projected .sender).stateAt 3 = 2 ∧ (∀ n, (projected .sender).events.get? (3+n) = none) ∧
    (∀ n, run.stateAt (5+n) .sender = 2) := by
  refine ⟨(projected .sender).observable_of_finite _ sender_events, ?_, ?_, ?_⟩
  · rw [show (3 : Nat) = 2+1 from rfl, Path.stateAt, sender_events]
    rfl
  · intro n
    rw [sender_events]
    exact List.getElem?_eq_none (by simp)
  · intro n
    rw [Nat.add_comm]
    rfl

/-- The clock ticks forever after the final visible input. -/
theorem global_trace : run.observable network = Word.ofList [.send, .poll] := by
  unfold Path.observable Path.actions Word.filter
  rw [Word.filterMap_filterMap, events]
  let f (e : Label × Global) := Option.guard (external network ·) e.1
  change (Word.cons _ (Word.cons _ (Word.cons _ (Word.cons _ (Word.cons _ ticks))))).filterMap f = _
  have ext a : external network a = (match a with | .send | .poll => true | _ => false) := by
    cases a <;> simp [external, roles]
  have suffix : ticks.filterMap f = Word.ofList [] :=
    Word.filterMap_eq_nil _ _ (fun n => by simp [ticks, Word.ofStream, f, Option.guard, ext])
  simp only [Word.filterMap_cons, suffix]
  simp [f, Option.guard, ext, Word.ofList_cons]

example : IsTrace network (Word.ofList [.send, .poll]) := ⟨run, initialized, global_trace⟩

/-- A component absent at every event has the empty execution from its initial state. -/
example : (projected .idle).events = Word.ofList [] ∧ (projected .idle).start = () := by
  refine ⟨Word.filterMap_eq_nil _ _ (fun n => ?_), rfl⟩
  change Path.localEvent (component .idle) (fun s : Global => s .idle) (schedule n, boundary (n+1)) = none
  cases schedule n <;> rfl

/-- Skipping the sender's private move and the poll leaves an infinite clock execution. -/
example : (projected .clock).events = Word.cons (.tick, 1) (Word.cons (.send, 2)
    (Word.cons (.tick, 3) (Word.ofStream (fun n => (.tick, n+4))))) := by
  let f := Path.localEvent (component .clock) (fun s : Global => s .clock)
  have suffix : ticks.filterMap f = Word.ofStream (fun n => (.tick, n+4)) :=
    Word.filterMap_ofStream _ _ _ (fun _ => rfl)
  change run.events.filterMap f = _
  rw [events]
  simp only [Word.filterMap_cons, suffix]
  rfl

/-- A productive infinite external trace, even though every local step is a self-loop. -/
def polling : Path Global Label :=
  ⟨config 0 false 0, Word.ofStream (fun _ => (.poll, config 0 false 0))⟩

theorem polling_execution : polling.IsExecution network := by
  refine ⟨fun _ => rfl, ?_⟩
  intro n a t h
  change some (Label.poll, config 0 false 0) = some (a,t) at h
  cases Option.some.inj h
  cases n <;> exact poll_step 0 false 0

example : (polling.project (component .receiver) (fun s => s .receiver)).events =
    Word.ofStream (fun _ => (.poll, false)) :=
  Word.filterMap_ofStream _ _ _ (fun _ => rfl)

example : IsTrace (component .receiver) (Word.ofStream (fun _ => .poll)) := by
  have visibility : external network .poll = true := by rw [external, roles]; rfl
  have obs : polling.observable network = Word.ofStream (fun _ => .poll) := by
    unfold Path.observable Path.actions Word.filter
    rw [Word.filterMap_filterMap]
    apply Word.filterMap_ofStream
    intro n
    simp [Option.guard, visibility]
  have tr := family_trace_projection compatible (w := _) ⟨polling, polling_execution, obs⟩ .receiver
  have selected : (Word.ofStream (fun _ => Label.poll)).filter (signature (component .receiver)) =
      Word.ofStream (fun _ => Label.poll) := Word.filterMap_ofStream _ _ _ (fun _ => rfl)
  exact selected ▸ tr

section Binary

private abbrev sender := component .sender
private abbrev receiver := component .receiver
private theorem pairCompatible : Compatible sender receiver :=
  compatible.pairwise .sender .receiver (by decide)

private def finitePath : Path (Nat × Bool) Label :=
  Path.ofList (0, false) [(.send, (1, true)), (.prepare, (2, true)), (.poll, (2, true))]

private theorem finite_execution : finitePath.IsExecution (product sender receiver pairCompatible) := by
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  intro n a t he
  match n with
  | 0 | 1 | 2 =>
    cases Option.some.inj he
    simp [product, Participates, combinedRole, component, role, advance, finitePath,
      Path.ofList, Path.stateAt, Word.ofList]
  | n+3 => contradiction

/-- The finite binary endpoints and filtered lists in the original execution relation. -/
example : Execution sender 0 [.send, .prepare, .poll] 2 ∧
    Execution receiver false [.send, .poll] true :=
  finite_binary_execution_projection pairCompatible finitePath finite_execution.2 rfl

example : (finitePath.observable (product sender receiver pairCompatible)).filter (signature sender) =
      Word.ofList [.send, .poll] ∧
    (finitePath.observable (product sender receiver pairCompatible)).filter (signature receiver) =
      Word.ofList [.send, .poll] :=
  finite_binary_trace_projection pairCompatible finitePath rfl

end Binary

#print axioms family_execution_projection
#print axioms family_trace_projection
#print axioms Path.project_terminal
#print axioms finite_binary_execution_projection
#print axioms finite_binary_trace_projection

end IOAProjectionChecks
