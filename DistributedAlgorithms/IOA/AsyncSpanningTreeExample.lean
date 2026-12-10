import DistributedAlgorithms.IOA.AsyncSpanningTreeTime
import DistributedAlgorithms.IOA.Invariants
import Mathlib.Data.Fintype.Prod

namespace DistributedAlgorithms.AsyncSpanningTree

open IOA

private abbrev V := Fin 3
private abbrev E := {ports : V × V // ports.1 ≠ ports.2}

private def rootMiddle : E := ⟨(0,1),by decide⟩
private def middleTarget : E := ⟨(1,2),by decide⟩
private def rootTarget : E := ⟨(0,2),by decide⟩

private def triangle : Wiring V E where
  source e := e.val.1
  target e := e.val.2
  reverse e := ⟨e.val.swap,Ne.symm e.property⟩
  source_reverse _ := rfl
  target_reverse _ := rfl
  reverse_reverse _ := rfl

private def beginning : Config V E :=
  fun c => match c with
  | .inl _ => initial
  | .inr _ => []

private def afterSend (s : Config V E) (e : E) : Config V E :=
  fun c => match c with
  | .inl v =>
    if e.val.1 = v then {node s v with sent := (Function.update (node s v).sent e true)}
    else node s v
  | .inr d => if e = d then queue s d++[()] else queue s d

private def afterReceive (s : Config V E) (e : E) : Config V E :=
  fun c => match c with
  | .inl v => if e.val.2 = v then takeSearch 0 v e (node s v) else node s v
  | .inr d => if e = d then (queue s d).tail else queue s d

private theorem sendStep (s : Config V E) (e : E)
    (live : (node s e.val.1).stopped = false)
    (active : discovered 0 e.val.1 (node s e.val.1))
    (unsent : (node s e.val.1).sent e = false)
    (eligible : ∀ p ∈ (node s e.val.1).parent, e ≠ triangle.reverse p) :
    (network triangle 0).step s (.send e ()) (afterSend s e) := by
  constructor
  · intro absent
    have owner := ((familyRole_absent_iff _ _).mp absent) (.inl e.val.1)
    simp [PointToPoint.family,endpoints,process,PointToPoint.role,PointToPoint.control,triangle] at owner
  · intro component
    cases component with
    | inl i =>
      change Participates (process triangle 0 i) (node s i) (.send e ()) (node (afterSend s e) i)
      by_cases here : e.val.1 = i
      · subst i
        simp [Participates,process,PointToPoint.role,PointToPoint.control,localStep,
          triangle,afterSend,node,live,active,unsent]
        intro u v valid edge
        exact eligible ⟨(u,v),valid⟩ (Option.mem_def.mpr edge)
      · simp [Participates,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener,
          triangle,afterSend,node,here]
        rfl
    | inr d =>
      change Participates (PointToPoint.fifo d : Automaton (List Unit) (Act V E))
        (queue s d) (.send e ()) (queue (afterSend s e) d)
      by_cases same : e = d
      · subst d
        simp [Participates,LabeledFIFO.channel,PointToPoint.port,SerialFIFO.single,
          SerialFIFO.channel,afterSend,queue]
      · simp [Participates,LabeledFIFO.channel,PointToPoint.port,SerialFIFO.single,
          afterSend,queue,same]
        rfl

private theorem receiveStep (s : Config V E) (e : E) (pending : queue s e = [()]) :
    (network triangle 0).step s (.receive e ()) (afterReceive s e) := by
  constructor
  · intro absent
    have owner := ((familyRole_absent_iff _ _).mp absent) (.inr e)
    simp [PointToPoint.family,LabeledFIFO.channel,PointToPoint.port] at owner
  · intro component
    cases component with
    | inl i =>
      change Participates (process triangle 0 i) (node s i) (.receive e ()) (node (afterReceive s e) i)
      by_cases here : e.val.2 = i
      · subst i
        simp [Participates,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener,
          localStep,triangle,afterReceive,node]
      · simp [Participates,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener,
          triangle,afterReceive,node,here]
        rfl
    | inr d =>
      change Participates (PointToPoint.fifo d : Automaton (List Unit) (Act V E))
        (queue s d) (.receive e ()) (queue (afterReceive s e) d)
      by_cases same : e = d
      · subst d
        have after : queue (afterReceive s e) e = [] := by
          change (if e = e then (queue s e).tail else queue s e) = []
          simp [pending]
        simp [Participates,LabeledFIFO.channel,PointToPoint.port,SerialFIFO.single,SerialFIFO.channel,
          pending,after]
      · simp [Participates,LabeledFIFO.channel,PointToPoint.port,SerialFIFO.single,
          afterReceive,queue,same]
        rfl

/-- In a three-node graph the direct root link exists, yet the target can
receive the search via the intermediate process first and retain that
two-hop parent path. -/
theorem first_arrival_can_use_two_hops :
    ∃ s, (network triangle 0).Reachable s ∧ Hops triangle 0 1 2 ∧
      (node s 2).parent = some middleTarget ∧ (node s 1).parent = some rootMiddle := by
  let s₁ := afterSend beginning rootMiddle
  let s₂ := afterReceive s₁ rootMiddle
  let s₃ := afterSend s₂ middleTarget
  let s₄ := afterReceive s₃ middleTarget
  have s₀ : (network triangle 0).Reachable beginning := by
    refine ⟨beginning,[],?_,.nil _⟩
    intro c
    cases c <;> rfl
  have step₁ : (network triangle 0).step beginning (.send rootMiddle ()) s₁ :=
    sendStep _ _ rfl (Or.inl rfl) rfl (by intro p hp; simp [beginning,node,initial] at hp)
  have step₂ : (network triangle 0).step s₁ (.receive rootMiddle ()) s₂ :=
    receiveStep _ _ (by decide)
  have step₃ : (network triangle 0).step s₂ (.send middleTarget ()) s₃ := by
    apply sendStep _ _
    · decide
    · exact Or.inr (by decide)
    · decide
    · intro p hp
      have equality : p = rootMiddle := by
        have h : (node s₂ (1 : V)).parent = some rootMiddle := by decide
        change p ∈ (node s₂ (1 : V)).parent at hp
        rw [h] at hp
        exact Option.some.inj (Option.mem_def.mp hp).symm
      subst p
      decide
  have step₄ : (network triangle 0).step s₃ (.receive middleTarget ()) s₄ :=
    receiveStep _ _ (by decide)
  refine ⟨s₄,(((s₀.step step₁).step step₂).step step₃).step step₄,?_,by decide,by decide⟩
  exact Hops.append (e := rootTarget) Hops.zero

end DistributedAlgorithms.AsyncSpanningTree
