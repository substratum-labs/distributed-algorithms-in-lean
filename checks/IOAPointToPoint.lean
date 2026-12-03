import DistributedAlgorithms.IOA.PointToPoint

namespace DistributedAlgorithms.IOA.PointToPoint.Checks

abbrev Label := Action Bool Unit Bool Unit Unit Unit

def line : Topology Bool Unit := ⟨fun _ => false, fun _ => true⟩

/-- A stop input sets the crash flag. A stopped endpoint still accepts inputs,
but its controlled actions are disabled. -/
def endpoint (i : Bool) : Automaton Bool Label where
  role := role line (.inl i)
  initial s := s = false
  step s a t :=
    (role line (.inl i) a = .input ∨
      ((role line (.inl i) a = .output ∨ role line (.inl i) a = .internal) ∧ s = false)) ∧
      t = (match a with | .stop _ => true | _ => s)
  initialized := ⟨false, rfl⟩
  step_labeled := by
    rintro s a t ⟨allowed, _⟩ habsent
    rcases allowed with h | ⟨h, _⟩ <;> simp_all
  input_enabled := by
    intro s a ha
    exact ⟨_, Or.inl ha, rfl⟩

def endpoints : Endpoints line (fun _ => Bool) Bool Unit Unit Unit :=
  ⟨endpoint, fun _ _ => rfl⟩

abbrev Config := (c : Component Bool Unit) → LocalState (fun _ => Bool) Bool c

def config (sender receiver : Bool) (queue : List Bool) : Config
  | .inl false => sender
  | .inl true => receiver
  | .inr () => queue

def stoppedReceiver : Path Config Label := Path.ofList (config false false []) [
  (.send () true, config false false [true]),
  (.stop true, config false true [true]),
  (.receive () true, config false true []),
  (.stop false, config true true [])]

private theorem present {a : Label} {c : Component Bool Unit}
    (h : (family endpoints c).role a ≠ .absent) :
    (network endpoints).role a ≠ .absent :=
  fun absent => h ((familyRole_absent_iff (family endpoints) a).1 absent c)

theorem stoppedReceiver_execution : stoppedReceiver.IsExecution (network endpoints) := by
  refine ⟨?_, ?_⟩
  · intro c
    cases c with
    | inl i => cases i <;> rfl
    | inr e => cases e; rfl
  intro n a t hit
  rcases n with _ | _ | _ | _ | n
  · cases hit
    refine ⟨present (c := .inl false) (by decide), ?_⟩
    intro c
    cases c with
    | inl i =>
      cases i <;> simp [Participates, role, control, listener,
        line, stoppedReceiver, family, endpoints, endpoint, config]
      all_goals simp [Path.stateAt, Path.ofList, Word.ofList, config]
      all_goals rfl
    | inr e =>
      cases e
      exact ⟨(.send, true), rfl, rfl⟩
  · cases hit
    refine ⟨present (c := .inl true) (by decide), ?_⟩
    intro c
    cases c with
    | inl i =>
      cases i <;> simp [Participates, role, control, listener,
        line, stoppedReceiver, family, endpoints, endpoint, config]
      all_goals simp [Path.stateAt, Path.ofList, Word.ofList, config]
      all_goals rfl
    | inr e => cases e; rfl
  · cases hit
    refine ⟨present (c := .inr ()) (by decide), ?_⟩
    intro c
    cases c with
    | inl i =>
      cases i <;> simp [Participates, role, control, listener,
        line, stoppedReceiver, family, endpoints, endpoint, config]
      all_goals simp [Path.stateAt, Path.ofList, Word.ofList, config]
      all_goals rfl
    | inr e =>
      cases e
      exact ⟨(.receive, true), rfl, rfl, rfl⟩
  · cases hit
    refine ⟨present (c := .inl false) (by decide), ?_⟩
    intro c
    cases c with
    | inl i =>
      cases i <;> simp [Participates, role, control, listener,
        line, stoppedReceiver, family, endpoints, endpoint, config]
      all_goals simp [Path.stateAt, Path.ofList, Word.ofList, config]
      all_goals rfl
    | inr e => cases e; rfl
  · cases hit

def processTasks (i : Bool) : TaskPartition (endpoints.process i) where
  Task := Unit
  member _ a := LocallyControlled (endpoints.process i) a
  nonempty _ := ⟨.respond i (), Or.inl (by simp [endpoints, endpoint, role, control])⟩
  covers a := ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩
  disjoint := fun _ _ => Subsingleton.elim _ _

private theorem halted_no_control (i : Bool) :
    ¬ (processTasks i).Enabled () true := by
  rintro ⟨a, t, controlled, allowed, _⟩
  rcases allowed with input | ⟨_, active⟩
  · rcases controlled with h | h <;> simp_all [endpoints, endpoint]
  · cases active

theorem stoppedReceiver_fair : stoppedReceiver.IsFairExecution (tasks endpoints processTasks) := by
  refine ⟨stoppedReceiver_execution, ?_⟩
  apply (stoppedReceiver.fair_iff_of_finite (tasks endpoints processTasks) rfl).2
  rintro ⟨c,task⟩ enabled
  have localEnabled := (family_task_enabled_iff (compatible endpoints)
    (localTasks endpoints processTasks) _ c task).1 enabled
  cases c with
  | inl i =>
    change Unit at task
    cases task
    exact halted_no_control i (by cases i <;> exact localEnabled)
  | inr e =>
    cases e
    change Unit at task
    cases task
    rcases localEnabled with ⟨a,t,member,⟨p,decode,step⟩⟩
    obtain ⟨m, receive⟩ := member
    rw [receive] at decode
    cases Option.some.inj decode
    have impossible : ([] : List Bool) = m :: t := ReliableFIFO.step_receive step
    cases impossible

example : sendCount stoppedReceiver 4 = 1 := rfl

example : ∃ k > 0, ∃ t, stoppedReceiver.events.get? k = some (.receive () true, t) ∧
    (linkReceived stoppedReceiver () k).length = (linkSent stoppedReceiver () 0).length :=
  network_send_eventually_received endpoints processTasks stoppedReceiver ()
    stoppedReceiver_fair (show stoppedReceiver.events.get? 0 =
      some (.send () true, config false false [true]) from rfl)

#print axioms compatible
#print axioms service_observable
#print axioms link_queue_balance
#print axioms network_receive_has_earlier_send
#print axioms network_send_eventually_received
#print axioms stoppedReceiver_fair

end DistributedAlgorithms.IOA.PointToPoint.Checks
