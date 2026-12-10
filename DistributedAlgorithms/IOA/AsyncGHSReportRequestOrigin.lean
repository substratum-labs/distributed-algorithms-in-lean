import DistributedAlgorithms.IOA.AsyncGHSReportCounter
import DistributedAlgorithms.IOA.AsyncGHSReportAggregation

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

private theorem settled_report_sender_has_core (run : r.IsExecution (network G))
    {a e w t} (sent : r.events.get? a = some (.send e (.report w),t)) :
    ∃ f, (r.stateAt a (.inl (G.source e))).core = some f := by
  obtain ⟨j,earlier,u,l,f,m,tail,event,head⟩ :=
    parent_port_has_earlier_initiate run a (sent_report_uses_parent run sent)
  have after := (congrArg State.core (service_head_effect run.2 event head)).trans
    (dispatch_initiate_stores_core ..)
  have post : r.stateAt (j+1) = u := by simp only [Path.stateAt,event]
  have present : (r.stateAt (j+1) (.inl (G.source e))).core ≠ none := by
    rw [post,after]
    simp
  have named := core_present_persists run earlier present
  cases value : (r.stateAt a (.inl (G.source e))).core with
  | none => exact (named value).elim
  | some f' => exact ⟨f',rfl⟩


/-- The named core, level and parent are backed by the most recent
Initiate service, including a repeated installation of the same tag. -/
theorem last_initiate_installs_current_report_tag (run : r.IsExecution (network G))
    {n i f} (named : (r.stateAt n (.inl i)).core = some f) :
    ∃ j < n, ∃ t p mode tail,
      r.events.get? j = some (.internal i (),t) ∧
      (r.stateAt j (.inl i)).inbox =
        (p,.initiate (r.stateAt n (.inl i)).level f mode) :: tail ∧
      (r.stateAt n (.inl i)).parent = some p ∧ NoInstallation r i (j+1) n := by
  induction n with
  | zero =>
    have init : r.start (.inl i) = initial := run.1 (.inl i)
    simp [Path.stateAt,init,initial] at named
  | succ k ih =>
    by_cases actual : ∃ t p l c mode tail, r.events.get? k = some (.internal i (),t) ∧
        (r.stateAt k (.inl i)).inbox = (p,.initiate l c mode) :: tail
    · obtain ⟨t,p,l,c,mode,tail,event,head⟩ := actual
      have effect := service_head_effect run.2 event head
      have post : r.stateAt (k+1) = t := by simp only [Path.stateAt,event]
      have core := (congrArg State.core effect).trans (dispatch_initiate_stores_core ..)
      have level := (congrArg State.level effect).trans (dispatch_initiate_sets_level ..)
      have parent := (congrArg State.parent effect).trans (dispatch_initiate_sets_parent ..)
      have sameCore : c = f := Option.some.inj (core.symm.trans (post ▸ named))
      refine ⟨k,Nat.lt_succ_self k,t,p,mode,tail,event,?_,?_,?_⟩
      · rw [post,level,← sameCore]
        exact head
      · rw [post]
        exact parent
      · intro j start finishBound t p l c mode tail event head
        exact (Nat.not_lt_of_ge start finishBound).elim
    · have noStep : NoInstallation r i k (k+1) := by
        intro j start finishBound t p l c mode tail event head
        have same : j = k := by omega
        subst j
        exact actual ⟨t,p,l,c,mode,tail,event,head⟩
      obtain ⟨core,level,parent⟩ :=
        metadata_preserved_without_installation run (Nat.le_succ k) noStep
      obtain ⟨j,earlier,t,p,mode,tail,event,head,oldParent,stable⟩ := ih (core.symm.trans named)
      refine ⟨j,earlier.trans (Nat.lt_succ_self k),t,p,mode,tail,event,?_,parent.trans oldParent,?_⟩
      · rwa [level]
      · intro l start finish t' p' l' c' mode' tail' service front
        by_cases older : l < k
        · exact stable l start older t' p' l' c' mode' tail' service front
        · exact noStep l (Nat.le_of_not_gt older) finish t' p' l' c' mode' tail' service front


/-- The earlier physical Initiate that installed the Report sender's
current parent also installed its exact level and core. -/
theorem buffered_report_traces_to_parent_initiate (run : r.IsExecution (network G))
    {n i p w} (buffered : (p,Packet.report w) ∈ (r.stateAt n (.inl i)).inbox) :
    G.source p = i ∧
      ∃ a d j b mode f s t u v,
        b < j ∧ j < a ∧ a < d ∧ d < n ∧
        r.events.get? a = some (.send (G.reverse p) (.report w),s) ∧
        r.events.get? d = some (.receive (G.reverse p) (.report w),t) ∧
        r.events.get? j = some (.internal (G.target p) (),u) ∧
        (∃ tail, (r.stateAt j (.inl (G.target p))).inbox =
          (G.reverse p,.initiate (r.stateAt a (.inl (G.target p))).level f mode) :: tail) ∧
        r.events.get? b = some (.send p
          (.initiate (r.stateAt a (.inl (G.target p))).level f mode),v) ∧
        (r.stateAt a (.inl (G.target p))).core = some f ∧
        NoInstallation r (G.target p) (j+1) a := by
  obtain ⟨owner,a,d,s,t,beforeReceive,beforeObserved,report,received,_,_,_,_,parent⟩ :=
    buffered_report_has_sender_snapshot run buffered
  obtain ⟨f,named⟩ := settled_report_sender_has_core run report
  rw [G.source_reverse] at named
  obtain ⟨j,earlier,u,q,mode,tail,service,head,installed,stable⟩ :=
    last_initiate_installs_current_report_tag run named
  have same := Option.some.inj (installed.symm.trans parent)
  subst q
  obtain ⟨_,h,prior,z,receive⟩ :=
    inbox_packet_has_receive run j (head ▸ List.mem_cons_self ..)
  obtain ⟨b,sentBefore,v,send,_⟩ := receive_has_wire_residence run receive
  rw [G.reverse_reverse] at send
  exact ⟨owner,a,d,j,b,mode,f,s,t,u,v,sentBefore.trans prior,earlier,beforeReceive,
    beforeObserved,report,received,service,⟨tail,head⟩,send,named,stable⟩

/-- A same-level searching Initiate really was counted for the sender
at the service where it was staged. A successor-level announcement
cannot satisfy this test. -/
theorem sent_same_level_search_was_counted (run : r.IsExecution (network G))
    {b p l f v} (sent : r.events.get? b = some (.send p (.initiate l f .searching),v))
    (same : l = (r.stateAt b (.inl (G.source p))).level) :
    ∃ j < b, ∃ t ms q tail,
      r.events.get? j = some (.internal (G.source p) (),t) ∧
      (r.stateAt j (.inl (G.source p))).inbox = (q,ms) :: tail ∧
      (p,.initiate l f .searching) ∈ (t (.inl (G.source p))).outbox ∧
      childSearchAt (t (.inl (G.source p))).level (p,.initiate l f .searching) = true ∧
      0 < ((t (.inl (G.source p))).outbox).countP (childSearchAt (t (.inl (G.source p))).level) := by
  let i := G.source p
  obtain ⟨j,earlier,a,t,event,absent,window⟩ :=
    staged_packet_has_stable_window run b (sent_packet_in_outbox run sent)
  have post : r.stateAt (j+1) = t := by simp only [Path.stateAt,event]
  have queued := post ▸ (window (j+1) (Nat.lt_succ_self j) earlier).1
  have part : Participates (process G i) (r.stateAt j (.inl i)) a (t (.inl i)) :=
    (run.2 j a t event).2 (.inl i)
  unfold Participates at part
  split at part
  · exact (absent (part ▸ queued)).elim
  · have move : localStep G i (r.stateAt j (.inl i)) a (t (.inl i)) := part
    rcases local_outbox_origin (cause := fun current q msg =>
      InitiateOrigin (G.incident i) G.weight current q msg p l f .searching)
      (fun _ => wake_no_initiate) (fun _ _ _ => dispatch_initiate_origin)
      move queued with old | ⟨q,msg,tail,rfl,head,_⟩
    · exact (absent old).elim
    · have level := (window b earlier le_rfl).2.1
      have count : childSearchAt (t (.inl i)).level (p,.initiate l f .searching) = true := by
        change (l == (t (.inl (G.source p))).level) = true
        simp only [same,level,beq_self_eq_true]
      exact ⟨j,earlier,t,msg,q,tail,event,head,queued,count,
        List.countP_pos_iff.mpr ⟨_,queued,count⟩⟩


/-- Classify the Initiate that installed the current tag and parent at
the sender of a real buffered Report. Only the same-level searching
case supplies a counted search request on the return direction. -/
theorem buffered_report_request_origin_cases (run : r.IsExecution (network G))
    {n i p w} (buffered : (p,Packet.report w) ∈ (r.stateAt n (.inl i)).inbox) :
    ∃ a b l f mode s v, b < a ∧ a < n ∧
      r.events.get? a = some (.send (G.reverse p) (.report w),s) ∧
      r.events.get? b = some (.send p (.initiate l f mode),v) ∧
      (r.stateAt a (.inl (G.target p))).level = l ∧
      (r.stateAt a (.inl (G.target p))).core = some f ∧
      (mode = .settled ∨ l = (r.stateAt b (.inl (G.source p))).level + 1 ∨
        ∃ j < b, ∃ u q msg tail,
          r.events.get? j = some (.internal (G.source p) (),u) ∧
          (r.stateAt j (.inl (G.source p))).inbox = (q,msg) :: tail ∧
          (p,.initiate l f .searching) ∈ (u (.inl (G.source p))).outbox ∧
          childSearchAt (u (.inl (G.source p))).level (p,.initiate l f .searching) = true) := by
  obtain ⟨_,a,d,j,b,mode,f,s,_,_,v,beforeInstall,beforeReport,beforeDelivery,beforeObserve,
    report,_,_,_,initiate,named,_⟩ := buffered_report_traces_to_parent_initiate run buffered
  refine ⟨a,b,_,f,mode,s,v,beforeInstall.trans beforeReport,beforeDelivery.trans beforeObserve,
    report,initiate,rfl,named,?_⟩
  cases mode with
  | settled => exact Or.inl rfl
  | searching =>
    rcases sent_initiate_has_sender_level_or_successor run initiate with same | successor
    · obtain ⟨k,earlier,u,msg,q,tail,event,head,queued,count,_⟩ :=
        sent_same_level_search_was_counted run initiate same
      exact Or.inr (Or.inr ⟨k,earlier,u,q,msg,tail,event,head,queued,count⟩)
    · exact Or.inr (Or.inl successor)


end DistributedAlgorithms.GHS.Protocol

