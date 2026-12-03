import DistributedAlgorithms.IOA.Multicast

namespace DistributedAlgorithms.IOA.Multicast.Examples

abbrev Label := Action Bool Bool Unit Unit Unit

/-- One submission per process; the process remains receptive to every input. -/
def endpoint (i : Bool) : Automaton Bool Label where
  role := role (.inl i)
  initial s := s = false
  step s a t := if role (.inl i) a = .input then t = s else
    match a with
    | .send src _ _ => src = i ∧ s = false ∧ t = true
    | _ => False
  initialized := ⟨false, rfl⟩
  step_labeled := by
    intro s a t st absent
    simp only [absent] at st
    cases a <;> try contradiction
    next src dest m =>
      obtain ⟨rfl, _, _⟩ := st
      simp [role, control] at absent
  input_enabled := by intro s a h; exact ⟨s, by simp [h]⟩

def endpoints : Endpoints (fun _ : Bool => Bool) Bool Unit Unit Unit :=
  ⟨endpoint, fun _ _ => rfl⟩

abbrev Config := NetworkState (fun _ : Bool => Bool) Bool

def config (a b : Bool) (aa ab ba bb : List Bool) : Config
  | .inl false => a
  | .inl true => b
  | .inr (false,false) => aa
  | .inr (false,true) => ab
  | .inr (true,false) => ba
  | .inr (true,true) => bb

def reversedOrders : Path Config Label := Path.ofList (config false false [] [] [] []) [
  (broadcast false false, config true false [false] [false] [] []),
  (broadcast true true, config true true [false] [false] [true] [true]),
  (.receive false false false, config true true [] [false] [true] [true]),
  (.receive true true true, config true true [] [false] [true] []),
  (.receive true false true, config true true [] [false] [] []),
  (.receive false true false, config true true [] [] [] [])]

private theorem present {a : Label} {c : Component Bool}
    (h : (family endpoints c).role a ≠ .absent) :
    (network endpoints).role a ≠ .absent :=
  fun absent => h ((familyRole_absent_iff (family endpoints) a).1 absent c)

theorem reversedOrders_execution : reversedOrders.IsExecution (network endpoints) := by
  refine ⟨?_, ?_⟩
  · intro c
    rcases c with i | ⟨src,dst⟩
    · cases i <;> rfl
    · cases src <;> cases dst <;> rfl
  intro n a t hit
  rcases n with _ | _ | _ | _ | _ | _ | n
  · cases hit
    refine ⟨present (c := .inl false) (by decide), ?_⟩
    intro c
    rcases c with i | ⟨src,dst⟩
    · cases i <;> simp [Participates, family, endpoints, endpoint, role, control, listener,
        broadcast, reversedOrders, Path.stateAt, Path.ofList, Word.ofList, config]
      all_goals rfl
    · cases src <;> cases dst
      all_goals first | exact ⟨(.send, false), rfl, rfl⟩ | rfl
  · cases hit
    refine ⟨present (c := .inl true) (by decide), ?_⟩
    intro c
    rcases c with i | ⟨src,dst⟩
    · cases i <;> simp [Participates, family, endpoints, endpoint, role, control, listener,
        broadcast, reversedOrders, Path.stateAt, Path.ofList, Word.ofList, config]
      all_goals rfl
    · cases src <;> cases dst
      all_goals first | exact ⟨(.send, true), rfl, rfl⟩ | rfl
  · cases hit
    refine ⟨present (c := .inr (false,false)) (by decide), ?_⟩
    intro c
    rcases c with i | ⟨src,dst⟩
    · cases i <;> simp [Participates, family, endpoints, endpoint, role, control, listener,
        broadcast, reversedOrders, Path.stateAt, Path.ofList, Word.ofList, config]
      all_goals rfl
    · cases src <;> cases dst
      all_goals first | exact ⟨(.receive, false), rfl, rfl, rfl⟩ | rfl
  · cases hit
    refine ⟨present (c := .inr (true,true)) (by decide), ?_⟩
    intro c
    rcases c with i | ⟨src,dst⟩
    · cases i <;> simp [Participates, family, endpoints, endpoint, role, control, listener,
        broadcast, reversedOrders, Path.stateAt, Path.ofList, Word.ofList, config]
      all_goals rfl
    · cases src <;> cases dst
      all_goals first | exact ⟨(.receive, true), rfl, rfl, rfl⟩ | rfl
  · cases hit
    refine ⟨present (c := .inr (true,false)) (by decide), ?_⟩
    intro c
    rcases c with i | ⟨src,dst⟩
    · cases i <;> simp [Participates, family, endpoints, endpoint, role, control, listener,
        broadcast, reversedOrders, Path.stateAt, Path.ofList, Word.ofList, config]
      all_goals rfl
    · cases src <;> cases dst
      all_goals first | exact ⟨(.receive, true), rfl, rfl, rfl⟩ | rfl
  · cases hit
    refine ⟨present (c := .inr (false,true)) (by decide), ?_⟩
    intro c
    rcases c with i | ⟨src,dst⟩
    · cases i <;> simp [Participates, family, endpoints, endpoint, role, control, listener,
        broadcast, reversedOrders, Path.stateAt, Path.ofList, Word.ofList, config]
      all_goals rfl
    · cases src <;> cases dst
      all_goals first | exact ⟨(.receive, false), rfl, rfl, rfl⟩ | rfl
  · cases hit

def processTasks (i : Bool) : TaskPartition (endpoints.process i) where
  Task := Unit
  member _ a := LocallyControlled (endpoints.process i) a
  nonempty _ := ⟨.respond i (), Or.inl (by simp [endpoints, endpoint, role, control])⟩
  covers a := ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩
  disjoint := fun _ _ => Subsingleton.elim _ _

private theorem sent_no_control (i : Bool) :
    ¬ (processTasks i).Enabled () true := by
  rintro ⟨a, t, controlled, step⟩
  have notInput : role (.inl i) a ≠ .input := by
    rcases controlled with control | control <;> simp_all [endpoints, endpoint]
  change (if role (.inl i) a = .input then t = true else _) at step
  rw [ite_eq_right notInput] at step
  cases a <;> simp_all

theorem reversedOrders_fair : reversedOrders.IsFairExecution (tasks endpoints processTasks) := by
  refine ⟨reversedOrders_execution, ?_⟩
  apply (reversedOrders.fair_iff_of_finite (tasks endpoints processTasks) rfl).2
  rintro ⟨c,k⟩ enabled
  have localEnabled := (family_task_enabled_iff (compatible endpoints)
    (localTasks endpoints processTasks) _ c k).1 enabled
  rcases c with i | ⟨src,dst⟩
  · change Unit at k
    cases k
    exact sent_no_control i (by cases i <;> exact localEnabled)
  · change Unit at k
    cases k
    rcases localEnabled with ⟨a,t,⟨m,h⟩,⟨p,h',step⟩⟩
    rw [h] at h'
    cases Option.some.inj h'
    have empty : ([] : List Bool) = m :: t := by
      have := ReliableFIFO.step_receive step
      cases src <;> cases dst <;> exact this
    cases empty

def deliveryOrder (dst : Bool) : List Bool :=
  (reversedOrders.events.finiteCut 6).filterMap fun e => match e.1 with
    | .receive src dest _ => if dest = dst then some src else none
    | _ => none

theorem different_cross_source_orders :
    reversedOrders.IsFairExecution (tasks endpoints processTasks) ∧
      deliveryOrder false = [false,true] ∧ deliveryOrder true = [true,false] :=
  ⟨reversedOrders_fair, rfl, rfl⟩

end DistributedAlgorithms.IOA.Multicast.Examples
