import DistributedAlgorithms.IOA.AsyncHybridBFSIntegratedFrontier
import DistributedAlgorithms.IOA.AsyncHybridBFSIntegratedSteps

namespace DistributedAlgorithms.HybridBFS.Integrated

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {block : Block}
variable {old : Node → Option Nat} {parents : Node → Option Edge}

def searchAction : Act Node Edge → Option (HybridBFS.Act Node Edge)
  | .send e (.work (.search m)) => some (.send e m)
  | .receive e (.work (.search m)) => some (.receive e m)
  | .stop i => some (.stop i)
  | _ => none

theorem local_projects {i : Node} {s t : LocalState Edge} {a : Act Node Edge}
    (step : localStep G root block old parents i s a t) (valid : FrontierInvariant block old i s) :
    match searchAction a with
    | none => projectWork G block old i t = projectWork G block old i s
    | some search => HybridBFS.localStep G block i (projectWork G block old i s) search (projectWork G block old i t) := by
  cases a with
  | invoke _ x => exact x.elim
  | stop j =>
    obtain ⟨here,rfl⟩ := step
    exact ⟨here,rfl⟩
  | respond j x =>
    cases x
    obtain ⟨_,_,_,_,_,_,rfl⟩ := step
    rfl
  | internal j c =>
    cases c with
    | begin =>
      obtain ⟨_,_,_,_,rfl⟩ := step
      simp only [searchAction,projectWork,control_activation_erases]
      congr 1
      exact (activate_credit_fields (G := G) (b := block) (old := old) i s).2.2.2
    | release =>
      obtain ⟨_,_,_,_,e,_,rfl⟩ := step
      rfl
  | send e frame =>
    cases frame with
    | acknowledgment =>
      obtain ⟨_,_,_,rfl⟩ := step
      rfl
    | work job =>
      cases job with
      | wake | register =>
        obtain ⟨_,_,_,_,_,rfl⟩ := step
        rfl
      | search m => exact local_search_send_projects step valid.2
  | receive e frame =>
    cases frame with
    | acknowledgment =>
      obtain ⟨_,rfl⟩ := step
      rfl
    | work job =>
      cases job with
      | search m => exact local_search_receive_projects step valid.1
      | register flag =>
        obtain ⟨_,rfl⟩ := step
        simp only [searchAction]
        unfold receiveWork
        split
        · rfl
        · unfold engageOrAck
          split <;> rfl
      | wake tag =>
        obtain ⟨_,rfl⟩ := step
        simp only [searchAction]
        unfold receiveWork
        split
        · rfl
        · have wake :
              perform G block old parents i e (.wake tag) s =
                if tag = block.base ∧ parents i = some e then activate G block old i s else s := rfl
          rw [wake]
          split
          · have proof : projectWork G block old i (activate G block old i s) =
                  projectWork G block old i s := by
                simp only [projectWork,control_activation_erases]
                congr 1
                exact (activate_credit_fields (G := G) (b := block) (old := old) i s).2.2.2
            unfold engageOrAck
            split <;> exact proof
          · unfold engageOrAck
            split <;> rfl

private theorem work_role (c : PointToPoint.Component Node Edge)
    {a : Act Node Edge} {b : HybridBFS.Act Node Edge} (kept : searchAction a = some b) :
    PointToPoint.role G.toTopology c a = PointToPoint.role G.toTopology c b := by
  cases a with
  | invoke _ x => exact x.elim
  | internal | respond => simp [searchAction] at kept
  | stop j => cases Option.some.inj kept; rfl
  | send e frame | receive e frame =>
    cases frame with
    | acknowledgment => simp [searchAction] at kept
    | work job =>
      cases job with
      | wake | register => simp [searchAction] at kept
      | search m =>
        simp only [searchAction,Option.some.injEq] at kept
        cases kept
        rfl

theorem endpoint_projection (i : Node) {s t : Config Node Edge} {a : Act Node Edge}
    (part : Participates (process G root block old parents i) (node s i) a (node t i))
    (valid : FrontierInvariant block old i (node s i)) :
    match searchAction a with
    | none => (projectWork G block old i (node t i)) = (projectWork G block old i (node s i))
    | some b => Participates (HybridBFS.process G block old parents i) (projectWork G block old i (node s i)) b (projectWork G block old i (node t i)) := by
  by_cases idle : (process G root block old parents i).role a = .absent
  · have other : node t i = node s i := by simpa [Participates,idle] using part
    cases kept : searchAction a with
    | none => rw [other]
    | some b =>
      have role := work_role (G := G) (.inl i) kept
      change (process G root block old parents i).role a = (HybridBFS.process G block old parents i).role b at role
      simp [Participates,← role,idle,other]
  · have participates : localStep G root block old parents i (node s i) a (node t i) := by
      rw [Participates,ite_eq_right idle] at part
      exact part
    have localWork := local_projects participates valid
    cases kept : searchAction a with
    | none => simpa only [kept] using localWork
    | some b =>
      have role := work_role (G := G) (.inl i) kept
      change (process G root block old parents i).role a = (HybridBFS.process G block old parents i).role b at role
      change Participates (HybridBFS.process G block old parents i) (projectWork G block old i (node s i)) b (projectWork G block old i (node t i))
      unfold Participates
      rw [← role,ite_eq_right idle]
      change HybridBFS.localStep G block i (projectWork G block old i (node s i)) b (projectWork G block old i (node t i))
      simpa only [kept] using localWork

omit [DecidableEq Node] in
theorem channel_projection (e : Edge) {s t : Config Node Edge} {a : Act Node Edge}
    (part : Participates (PointToPoint.fifo e : Automaton (List Frame) (Act Node Edge))
      (transit s e) a (transit t e)) :
    match searchAction a with
    | none => (transit t e).filterMap searchFrame = (transit s e).filterMap searchFrame
    | some b => Participates (PointToPoint.fifo e : Automaton (List HybridBFS.Frame) (HybridBFS.Act Node Edge))
        ((transit s e).filterMap searchFrame) b ((transit t e).filterMap searchFrame) := by
  cases a with
  | invoke _ x => exact x.elim
  | stop | respond | internal =>
    have same : transit t e = transit s e := by simpa [Participates,PointToPoint.port,LabeledFIFO.channel] using part
    simp [searchAction,Participates,PointToPoint.port,LabeledFIFO.channel,same]
  | send d frame =>
    by_cases port : d = e
    · subst d
      have update : transit t e = transit s e ++ [frame] := by
        simpa [Participates,PointToPoint.port,LabeledFIFO.channel,SerialFIFO.single,SerialFIFO.channel] using part
      cases frame with
      | acknowledgment =>
        simp [searchAction,update,searchFrame,List.filterMap_cons]
      | work job =>
        cases job <;> simp [searchAction,Participates,PointToPoint.port,LabeledFIFO.channel,SerialFIFO.single,SerialFIFO.channel,
          update,List.filterMap_append,List.filterMap_cons,searchFrame]
    · have same : transit t e = transit s e := by
        simpa [Participates,PointToPoint.port,LabeledFIFO.channel,port] using part
      cases frame with
      | acknowledgment => exact congrArg (List.filterMap searchFrame) same
      | work job =>
        cases job <;> simp [searchAction,Participates,PointToPoint.port,LabeledFIFO.channel,port,same]
  | receive d frame =>
    by_cases port : d = e
    · subst d
      have update : transit s e = frame :: transit t e := by
        simpa [Participates,PointToPoint.port,LabeledFIFO.channel,SerialFIFO.single,SerialFIFO.channel] using part
      cases frame with
      | acknowledgment =>
        simp [searchAction,update,searchFrame,List.filterMap_cons]
      | work job =>
        cases job <;> simp [searchAction,Participates,PointToPoint.port,LabeledFIFO.channel,SerialFIFO.single,SerialFIFO.channel,
          update,List.filterMap_cons,searchFrame]
    · have same : transit t e = transit s e := by
        simpa [Participates,PointToPoint.port,LabeledFIFO.channel,port] using part
      cases frame with
      | acknowledgment => exact congrArg (List.filterMap searchFrame) same
      | work job =>
        cases job <;> simp [searchAction,Participates,PointToPoint.port,LabeledFIFO.channel,port,same]

/-- Each detector transition either is a legal underlying network step
or leaves the complete underlying network state unchanged. -/
theorem step_projects {s t : Config Node Edge} {a : Act Node Edge}
    (step : (network G root block old parents).step s a t)
    (valid : ∀ i, FrontierInvariant block old i (node s i)) :
    match searchAction a with
    | none => projectConfig G block old t = projectConfig G block old s
    | some b => (HybridBFS.network G block old parents).step (projectConfig G block old s) b (projectConfig G block old t) := by
  cases kept : searchAction a with
  | none =>
    funext c
    cases c with
    | inl i =>
      change (projectWork G block old i (node t i)) = (projectWork G block old i (node s i))
      simpa only [kept] using endpoint_projection i (step.2 (.inl i)) (valid i)
    | inr e =>
      change (transit t e).filterMap searchFrame = (transit s e).filterMap searchFrame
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
        change Participates (HybridBFS.process G block old parents i) (projectWork G block old i (node s i)) b (projectWork G block old i (node t i))
        simpa only [kept] using endpoint_projection i (step.2 (.inl i)) (valid i)
      | inr e =>
        change Participates (PointToPoint.fifo e : Automaton (List HybridBFS.Frame) (HybridBFS.Act Node Edge))
          ((transit s e).filterMap searchFrame) b ((transit t e).filterMap searchFrame)
        simpa only [kept] using channel_projection e (step.2 (.inr e))



end DistributedAlgorithms.HybridBFS.Integrated

