import DistributedAlgorithms.IOA.AsyncGHSInboxOccurrences

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- A Report at the head of the actual inbox traces through its own
delivery and physical send. At that send, the last parent installation
also traces through the exact delivered Initiate occurrence at its head. -/
theorem report_head_has_exact_parent_request (run : r.IsExecution (network G))
    {n i p w tail} (head : (r.stateAt n (.inl i)).inbox = (p,.report w) :: tail) :
    ∃ a d j b h l f mode s t u v z labels reportLabels,
      b < h ∧ h < j ∧ j < a ∧ a < d ∧ d < n ∧
      inboxOccurrences G r i n = (d,p,.report w) :: reportLabels ∧
      r.events.get? d = some (.receive (G.reverse p) (.report w),t) ∧
      r.events.get? a = some (.send (G.reverse p) (.report w),s) ∧
      r.events.get? j = some (.internal (G.target p) (),u) ∧
      inboxOccurrences G r (G.target p) j = (h,G.reverse p,.initiate l f mode) :: labels ∧
      r.events.get? h = some (.receive p (.initiate l f mode),z) ∧
      r.events.get? b = some (.send p (.initiate l f mode),v) ∧
      NoInstallation r (G.target p) (j+1) a ∧
      (r.stateAt a (.inl (G.target p))).level = l ∧
      (r.stateAt a (.inl (G.target p))).core = some f ∧
      WireOccurrenceMatch r (G.reverse p) a d ∧ WireOccurrenceMatch r p b h := by
  obtain ⟨d,before,reportLabels,t,pos,delivered⟩ := inbox_head_occurrence_has_delivery G run head
  obtain ⟨a,earlier,s,sent,reportOrdinal⟩ := receive_has_wire_occurrence run delivered
  have parent := sent_report_uses_parent run sent
  rw [G.source_reverse] at parent
  obtain ⟨k,prior,kPost,lev,core,kind,kTail,kEvent,kHead⟩ :=
    parent_port_has_earlier_initiate run a parent
  have kCore := (congrArg State.core (service_head_effect run.2 kEvent kHead)).trans
    (dispatch_initiate_stores_core ..)
  have post : r.stateAt (k+1) = kPost := by simp only [Path.stateAt,kEvent]
  have hasCore : (r.stateAt (k+1) (.inl (G.target p))).core ≠ none := by
    rw [post,kCore]
    simp
  have named := core_present_persists run prior hasCore
  cases coreValue : (r.stateAt a (.inl (G.target p))).core with
  | none => exact (named coreValue).elim
  | some f =>
    obtain ⟨j,install,u,q,mode,jTail,jEvent,jHead,jParent,stable⟩ :=
      last_initiate_installs_current_report_tag run coreValue
    have same := Option.some.inj (jParent.symm.trans parent)
    subst q
    obtain ⟨h,arrived,labels,z,initPos,initReceive⟩ := inbox_head_occurrence_has_delivery G run jHead
    rw [G.reverse_reverse] at initReceive
    obtain ⟨b,sentFirst,v,initSend,initOrdinal⟩ := receive_has_wire_occurrence run initReceive
    exact ⟨a,d,j,b,h,_,f,mode,s,t,u,v,z,labels,reportLabels,sentFirst,arrived,install,
      earlier,before,pos,delivered,sent,jEvent,initPos,initReceive,initSend,stable,rfl,coreValue,reportOrdinal,initOrdinal⟩


end DistributedAlgorithms.GHS.Protocol

