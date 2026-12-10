import DistributedAlgorithms.IOA.AsyncBellmanFordHistory
import DistributedAlgorithms.IOA.Invariants

namespace DistributedAlgorithms.AsyncBellmanFord

open IOA
open AsyncSpanningTree (Wiring)
open scoped NNReal

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {w : Weights G}

abbrev inTransit (s : Config Node Edge) (e : Edge) : List ℝ≥0 := s (.inr e)

def afterSend (G : Wiring Node Edge) (s : Config Node Edge) (e : Edge) (value : ℝ≥0) (tail : List ℝ≥0) :
    Config Node Edge :=
  fun c => match c with
  | .inl i => if G.source e = i then
      {node s i with pending := Function.update (node s i).pending e tail} else node s i
  | .inr d => if e = d then inTransit s d ++ [value] else inTransit s d

noncomputable def afterReceive (G : Wiring Node Edge) (w : Weights G) (s : Config Node Edge) (e : Edge) (value : ℝ≥0)
    (tail : List ℝ≥0) : Config Node Edge :=
  fun c => match c with
  | .inl i => if G.target e = i then relax G w i e value (node s i) else node s i
  | .inr d => if e = d then tail else inTransit s d

theorem real_send_step (s : Config Node Edge) (e : Edge) {m : ℝ≥0} {tail : List ℝ≥0}
    (running : (node s (G.source e)).stopped = false)
    (queued : (node s (G.source e)).pending e = m::tail) :
    (network G root w).step s (.send e m) (afterSend G s e m tail) := by
  constructor
  · intro absent
    have owner := ((familyRole_absent_iff _ _).mp absent) (.inl (G.source e))
    simp [PointToPoint.family,endpoints,process,PointToPoint.role,PointToPoint.control] at owner
  · intro component
    cases component with
    | inl i =>
      change Participates (process G root w i) (node s i) (.send e m) (node (afterSend G s e m tail) i)
      by_cases here : G.source e = i
      · subst i
        simp only [Participates,process,PointToPoint.role,PointToPoint.control,Option.some.injEq,
          ite_true]
        exact ⟨rfl,running,tail,queued,by simp [afterSend,node]⟩
      · simp [Participates,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener,
          afterSend,node,here]
        rfl
    | inr d =>
      change Participates (PointToPoint.fifo d : Automaton (List ℝ≥0) (Act Node Edge))
        (inTransit s d) (.send e m) (inTransit (afterSend G s e m tail) d)
      by_cases same : e = d
      · subst d
        simp [Participates,LabeledFIFO.channel,PointToPoint.port,SerialFIFO.single,
          SerialFIFO.channel,afterSend,inTransit]
      · simp [Participates,LabeledFIFO.channel,PointToPoint.port,SerialFIFO.single,
          SerialFIFO.channel,afterSend,inTransit,same]
        rfl

theorem real_receive_step (s : Config Node Edge) (e : Edge) {m : ℝ≥0} {tail : List ℝ≥0}
    (queued : inTransit s e = m::tail) :
    (network G root w).step s (.receive e m) (afterReceive G w s e m tail) := by
  constructor
  · intro absent
    have owner := ((familyRole_absent_iff _ _).mp absent) (.inr e)
    simp [PointToPoint.family,LabeledFIFO.channel,PointToPoint.port] at owner
  · intro component
    cases component with
    | inl i =>
      change Participates (process G root w i) (node s i) (.receive e m) (node (afterReceive G w s e m tail) i)
      by_cases here : G.target e = i
      · subst i
        simp [Participates,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener,
          localStep,afterReceive,node]
      · simp [Participates,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener,
          afterReceive,node,here]
        rfl
    | inr d =>
      change Participates (PointToPoint.fifo d : Automaton (List ℝ≥0) (Act Node Edge))
        (inTransit s d) (.receive e m) (inTransit (afterReceive G w s e m tail) d)
      by_cases same : e = d
      · subst d
        simp [Participates,LabeledFIFO.channel,PointToPoint.port,SerialFIFO.single,
          SerialFIFO.channel,afterReceive,inTransit,queued]
      · simp [Participates,LabeledFIFO.channel,PointToPoint.port,SerialFIFO.single,
          SerialFIFO.channel,afterReceive,inTransit,same]
        rfl

/-- Forward one waiting advertisement with an empty channel using a
consecutive pair of actual send and receive transitions. -/
theorem forward_once (s : Config Node Edge) (e : Edge) {m : ℝ≥0} {tail : List ℝ≥0}
    (active : (node s (G.source e)).stopped = false)
    (queued : (node s (G.source e)).pending e = m::tail)
    (empty : inTransit s e = []) :
    let middle := afterSend G s e m tail
    let finish := afterReceive G w middle e m []
    (network G root w).step s (.send e m) middle ∧
      (network G root w).step middle (.receive e m) finish ∧
      inTransit finish e = [] := by
  dsimp only
  refine ⟨real_send_step s e active queued,real_receive_step _ e ?_,?_⟩
  · simp [inTransit,afterSend,empty]
  · simp [inTransit,afterReceive]

/-- A waiting output list can all be sent without delivering the channel.
The resulting FIFO holds those actual advertisements in the same order. -/
theorem send_pending_list (s : Config Node Edge) (e : Edge) (packets : List ℝ≥0)
    (active : (node s (G.source e)).stopped = false)
    (queued : (node s (G.source e)).pending e = packets) :
    ∃ t, Execution (network G root w) s (packets.map (fun m => .send e m)) t ∧
      inTransit t e = inTransit s e ++ packets := by
  induction packets generalizing s with
  | nil => exact ⟨s,.nil s,(List.append_nil _).symm⟩
  | cons m tail ih =>
    let next := afterSend G s e m tail
    have step : (network G root w).step s (.send e m) next := real_send_step s e active queued
    have nextLocal : node next (G.source e) =
        {node s (G.source e) with pending := Function.update (node s (G.source e)).pending e tail} := by
      simp [next,node,afterSend]
    have still : (node next (G.source e)).stopped = false := by rw [nextLocal]; exact active
    have remaining : (node next (G.source e)).pending e = tail := by
      rw [nextLocal]
      exact Function.update_self _ _ _
    obtain ⟨t,done,channel⟩ := ih next still remaining
    have added : inTransit next e = inTransit s e ++ [m] := by simp [next,afterSend,inTransit]
    exact ⟨t,.cons step done,by rw [channel,added,List.append_assoc]; rfl⟩

end DistributedAlgorithms.AsyncBellmanFord
