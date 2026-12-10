import DistributedAlgorithms.IOA.AsyncBellmanFordDetectorOwnership

namespace DistributedAlgorithms.AsyncBellmanFord.Detector

open IOA
open AsyncSpanningTree (Wiring)
open scoped NNReal

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {w : Weights G}

def frameValue : Frame → Option ℝ≥0
  | .work m => some m
  | .acknowledgment => none

/-- Erase detector fields and acknowledgment frames, retaining the actual
ordered work payloads in each physical FIFO. -/
def workState (s : Config Node Edge) : AsyncBellmanFord.Config Node Edge :=
  fun c => match c with
  | .inl i => (localAt s i).work
  | .inr e => (transit s e).filterMap frameValue

private theorem work_role (c : PointToPoint.Component Node Edge)
    {a : Act Node Edge} {b : AsyncBellmanFord.Act Node Edge} (kept : workAction a = some b) :
    PointToPoint.role G.toTopology c a = PointToPoint.role G.toTopology c b := by
  cases a with
  | invoke _ x => exact x.elim
  | internal | respond => simp [workAction] at kept
  | stop j => cases Option.some.inj kept; rfl
  | send e frame | receive e frame =>
    cases frame with
    | acknowledgment => simp [workAction] at kept
    | work m => cases Option.some.inj kept; rfl

private theorem endpoint_projection (i : Node) {s t : Config Node Edge} {a : Act Node Edge}
    (part : Participates (process G root w i) (localAt s i) a (localAt t i)) :
    match workAction a with
    | none => (localAt t i).work = (localAt s i).work
    | some b => Participates (AsyncBellmanFord.process G root w i) (localAt s i).work b (localAt t i).work := by
  by_cases idle : (process G root w i).role a = .absent
  · have other : localAt t i = localAt s i := by simpa [Participates,idle] using part
    cases kept : workAction a with
    | none => rw [other]
    | some b =>
      have role := work_role (G := G) (.inl i) kept
      change (process G root w i).role a = (AsyncBellmanFord.process G root w i).role b at role
      simp [Participates,← role,idle,other]
  · have participates : localStep G root w i (localAt s i) a (localAt t i) := by
      rw [Participates,ite_eq_right idle] at part
      exact part
    have localWork := preserves_local_work G root w participates
    cases kept : workAction a with
    | none => simpa only [kept] using localWork
    | some b =>
      have role := work_role (G := G) (.inl i) kept
      change (process G root w i).role a = (AsyncBellmanFord.process G root w i).role b at role
      change Participates (AsyncBellmanFord.process G root w i) (localAt s i).work b (localAt t i).work
      unfold Participates
      rw [← role,ite_eq_right idle]
      change AsyncBellmanFord.localStep G w i (localAt s i).work b (localAt t i).work
      simpa only [kept] using localWork

omit [DecidableEq Node] in
private theorem channel_projection (e : Edge) {s t : Config Node Edge} {a : Act Node Edge}
    (part : Participates (PointToPoint.fifo e : Automaton (List Frame) (Act Node Edge))
      (transit s e) a (transit t e)) :
    match workAction a with
    | none => (transit t e).filterMap frameValue = (transit s e).filterMap frameValue
    | some b => Participates (PointToPoint.fifo e : Automaton (List ℝ≥0) (AsyncBellmanFord.Act Node Edge))
        ((transit s e).filterMap frameValue) b ((transit t e).filterMap frameValue) := by
  cases a with
  | invoke _ x => exact x.elim
  | stop | respond | internal =>
    have same : transit t e = transit s e := by simpa [Participates,PointToPoint.port,LabeledFIFO.channel] using part
    simp [workAction,Participates,PointToPoint.port,LabeledFIFO.channel,same]
  | send d frame =>
    by_cases port : d = e
    · subst d
      have update : transit t e = transit s e ++ [frame] := by
        simpa [Participates,PointToPoint.port,LabeledFIFO.channel,SerialFIFO.single,SerialFIFO.channel] using part
      cases frame <;>
        simp [workAction,Participates,PointToPoint.port,LabeledFIFO.channel,SerialFIFO.single,SerialFIFO.channel,
          update,List.filterMap_append,List.filterMap_cons,frameValue]; rfl
    · have same : transit t e = transit s e := by
        simpa [Participates,PointToPoint.port,LabeledFIFO.channel,port] using part
      cases frame <;> simp [workAction,Participates,PointToPoint.port,LabeledFIFO.channel,port,same]
  | receive d frame =>
    by_cases port : d = e
    · subst d
      have update : transit s e = frame :: transit t e := by
        simpa [Participates,PointToPoint.port,LabeledFIFO.channel,SerialFIFO.single,SerialFIFO.channel] using part
      cases frame <;>
        simp [workAction,Participates,PointToPoint.port,LabeledFIFO.channel,SerialFIFO.single,SerialFIFO.channel,
          update,List.filterMap_cons,frameValue]; rfl
    · have same : transit t e = transit s e := by
        simpa [Participates,PointToPoint.port,LabeledFIFO.channel,port] using part
      cases frame <;> simp [workAction,Participates,PointToPoint.port,LabeledFIFO.channel,port,same]

/-- Each detector transition either is a legal underlying network step
or leaves the complete underlying network state unchanged. -/
theorem step_projects {s t : Config Node Edge} {a : Act Node Edge}
    (step : (network G root w).step s a t) :
    match workAction a with
    | none => workState t = workState s
    | some b => (AsyncBellmanFord.network G root w).step (workState s) b (workState t) := by
  cases kept : workAction a with
  | none =>
    funext c
    cases c with
    | inl i =>
      change (localAt t i).work = (localAt s i).work
      simpa only [kept] using endpoint_projection i (step.2 (.inl i))
    | inr e =>
      change (transit t e).filterMap frameValue = (transit s e).filterMap frameValue
      simpa only [kept] using channel_projection e (step.2 (.inr e))
  | some b =>
    constructor
    · intro absent
      apply step.1
      apply (familyRole_absent_iff _ _).mpr
      intro c
      have componentAbsent := (familyRole_absent_iff _ _).mp absent c
      rw [PointToPoint.family_role] at componentAbsent ⊢
      exact (work_role c kept).trans componentAbsent
    · intro c
      cases c with
      | inl i =>
        change Participates (AsyncBellmanFord.process G root w i) (localAt s i).work b (localAt t i).work
        simpa only [kept] using endpoint_projection i (step.2 (.inl i))
      | inr e =>
        change Participates (PointToPoint.fifo e : Automaton (List ℝ≥0) (AsyncBellmanFord.Act Node Edge))
          ((transit s e).filterMap frameValue) b ((transit t e).filterMap frameValue)
        simpa only [kept] using channel_projection e (step.2 (.inr e))

theorem initial_projects {s : Config Node Edge} (init : (network G root w).initial s) :
    (AsyncBellmanFord.network G root w).initial (workState s) := by
  intro c
  cases c with
  | inl i =>
    change (localAt s i).work = AsyncBellmanFord.initial G root i
    have eq : localAt s i = start G root i := init (.inl i)
    rw [eq]
    rfl
  | inr e =>
    change (transit s e).filterMap frameValue = []
    have eq : transit s e = [] := init (.inr e)
    rw [eq]
    rfl

/-- Erasing detector actions from a finite legal execution preserves an
exact legal execution of the original weighted FIFO network. -/
theorem finite_execution_projects {s t : Config Node Edge} {labels : List (Act Node Edge)}
    (run : Execution (network G root w) s labels t) :
    Execution (AsyncBellmanFord.network G root w) (workState s) (labels.filterMap workAction) (workState t) := by
  induction run with
  | nil => exact .nil _
  | @cons s u t a as step _ ih =>
    have projected := step_projects step
    cases kept : workAction a with
    | none =>
      simp only [kept] at projected
      simpa only [List.filterMap_cons,kept,projected] using ih
    | some b =>
      simp only [kept] at projected
      simpa only [List.filterMap_cons,kept] using Execution.cons projected ih

end DistributedAlgorithms.AsyncBellmanFord.Detector
