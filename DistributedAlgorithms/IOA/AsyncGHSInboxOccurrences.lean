import DistributedAlgorithms.IOA.AsyncGHSReportRequestOrigin

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]

/-- Ghost representation of the inbox. Each entry remembers the
unique event index that delivered its copy. Deferral moves the
head with its label, even when another copy has equal payload. -/
def inboxOccurrences (G : Links Node Port)
    (r : Path (Config Node Port) (Action Node Port)) (i : Node) :
    Nat → List (Nat × (Port × Packet))
  | 0 => []
  | n+1 =>
    let earlier := inboxOccurrences G r i n
    match r.events.get? n with
    | some (.receive e m,_) =>
      if G.target e = i then earlier ++ [(n,G.reverse e,m)] else earlier
    | some (.internal j (),t) =>
      if j = i then
        if (t (.inl i)).inbox.length = earlier.length then
          earlier.tail ++ earlier.take 1
        else earlier.tail
      else earlier
    | _ => earlier

private theorem internal_inbox_snapshot {G : Links Node Port}
    {r : Path (Config Node Port) (Action Node Port)} (run : r.Legal (network G))
    {n i t} (event : r.events.get? n = some (.internal i (),t)) :
    ∃ p m tail, (r.stateAt n (.inl i)).inbox = (p,m) :: tail ∧
      ((t (.inl i)).inbox = tail ∨ (t (.inl i)).inbox = tail ++ [(p,m)]) := by
  have part : Participates (process G i) (r.stateAt n (.inl i)) (.internal i ()) (t (.inl i)) :=
    (run n _ t event).2 (.inl i)
  have move : localStep G i (r.stateAt n (.inl i)) (.internal i ()) (t (.inl i)) := by
    simpa [Participates,process,PointToPoint.role,PointToPoint.control] using part
  have existsHead := List.exists_cons_of_ne_nil move.2.2.2.1
  obtain ⟨⟨p,m⟩,tail,head⟩ := existsHead
  refine ⟨p,m,tail,head,?_⟩
  rw [service_head_effect run event head]
  exact dispatch_inbox_shape _ _ _ _ _

omit [DecidableEq Node] [DecidableEq Port] in
private theorem ghost_rotate_erases {xs : List (Nat × (Port × Packet))}
    {p : Port} {m : Packet} {tail : List (Port × Packet)}
    (shape : xs.map Prod.snd = (p,m) :: tail) :
    xs.tail.map Prod.snd = tail ∧ (xs.tail ++ xs.take 1).map Prod.snd = tail ++ [(p,m)] := by
  cases xs with
  | nil => simp at shape
  | cons label rest =>
    obtain ⟨head,suffix⟩ := List.cons.inj shape
    simp [head,suffix]

/-- Erasing delivery labels recovers every actual local inbox. -/
theorem inbox_occurrences_erase
    (G : Links Node Port) {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) (i : Node) (n : Nat) :
    (inboxOccurrences G r i n).map Prod.snd = (r.stateAt n (.inl i)).inbox := by
  induction n with
  | zero =>
    have start : r.start (.inl i) = initial := run.1 (.inl i)
    simp [inboxOccurrences,Path.stateAt,start,initial]
  | succ n ih =>
    cases event : r.events.get? n with
    | none => simpa only [inboxOccurrences,Path.stateAt,event] using ih
    | some hit =>
      obtain ⟨a,t⟩ := hit
      have post : r.stateAt (n+1) = t := by simp only [Path.stateAt,event]
      rw [post]
      cases a with
      | respond _ x => exact x.elim
      | internal j x =>
        cases x
        by_cases same : j = i
        · subst j
          obtain ⟨p,m,tail,shape,popped | deferred⟩ := internal_inbox_snapshot run.2 event
          all_goals
            have erased := ih.trans shape
            have length : (inboxOccurrences G r i n).length = tail.length + 1 := by
              simpa using congrArg List.length erased
            obtain ⟨pop,rotate⟩ := ghost_rotate_erases erased
          · have shorter : tail.length ≠ (inboxOccurrences G r i n).length := by
              rw [length]
              omega
            simpa only [inboxOccurrences,event,ite_eq_left rfl,ite_true,ite_eq_right shorter,popped] using pop
          · have retained : (tail ++ [(p,m)]).length = (inboxOccurrences G r i n).length := by
              simp [length]
            simpa only [inboxOccurrences,event,ite_eq_left rfl,ite_true,ite_eq_left retained,deferred] using rotate
        · have frame := internal_other_node G (run.2 n _ t event) same
          simpa only [inboxOccurrences,event,ite_eq_right same,frame] using ih
      | receive e m =>
        have part : Participates (process G i) (r.stateAt n (.inl i)) (.receive e m) (t (.inl i)) :=
          (run.2 n _ t event).2 (.inl i)
        unfold Participates at part
        by_cases same : G.target e = i
        · have move : localStep G i (r.stateAt n (.inl i)) (.receive e m) (t (.inl i)) := by
            simpa [process,PointToPoint.role,PointToPoint.listener,PointToPoint.control,same] using part
          simp only [inboxOccurrences,event,ite_eq_left same,List.map_append,List.map_cons,
            List.map_nil,ih,move.2]
        · have sameState : @Eq (State Port) (t (.inl i)) (r.stateAt n (.inl i)) := by
            simpa [process,PointToPoint.role,PointToPoint.listener,PointToPoint.control,same] using part
          have frame := congrArg State.inbox sameState
          simpa only [inboxOccurrences,event,ite_eq_right same,frame] using ih
      | invoke j x =>
        cases x
        have part := (run.2 n _ t event).2 (.inl i)
        unfold Participates at part
        have frame : (t (.inl i)).inbox = (r.stateAt n (.inl i)).inbox := by
          split at part
          · rw [part]
          · have effect : localStep G i (r.stateAt n (.inl i)) (.invoke j ()) (t (.inl i)) := part
            rw [effect.2]
            have keepInbox (s : State Port) : (wakeInput G i s).inbox = s.inbox := by
              unfold wakeInput
              split
              · rfl
              · exact wake_inbox _ _ _
            exact keepInbox _
        simpa only [inboxOccurrences,event,frame] using ih
      | stop j =>
        have part := (run.2 n _ t event).2 (.inl i)
        unfold Participates at part
        have frame : (t (.inl i)).inbox = (r.stateAt n (.inl i)).inbox := by
          split at part
          · rw [part]
          · have effect : localStep G i (r.stateAt n (.inl i)) (.stop j) (t (.inl i)) := part
            rw [effect.2]
        simpa only [inboxOccurrences,event,frame] using ih
      | send e m =>
        have part := (run.2 n _ t event).2 (.inl i)
        unfold Participates at part
        have frame : (t (.inl i)).inbox = (r.stateAt n (.inl i)).inbox := by
          split at part
          · rw [part]
          · have effect : localStep G i (r.stateAt n (.inl i)) (.send e m) (t (.inl i)) := part
            obtain ⟨_,_,_,_,after⟩ := effect
            rw [after]
        simpa only [inboxOccurrences,event,frame] using ih


omit [DecidableEq Port] in
/-- The label carried by an inbox occurrence is an actual delivery
of that copy, on the physically paired wire, strictly before observation. -/
theorem inbox_occurrence_label_is_delivery
    (G : Links Node Port) {r : Path (Config Node Port) (Action Node Port)}
    {i n d p msg} (entry : (d,p,msg) ∈ inboxOccurrences G r i n) :
    d < n ∧ ∃ t, r.events.get? d = some (.receive (G.reverse p) msg,t) ∧
      G.target (G.reverse p) = i := by
  induction n with
  | zero => simp [inboxOccurrences] at entry
  | succ n ih =>
    have keep (older : (d,p,msg) ∈ inboxOccurrences G r i n) :
        d < n+1 ∧ ∃ t, r.events.get? d = some (.receive (G.reverse p) msg,t) ∧
          G.target (G.reverse p) = i := by
      obtain ⟨before,delivery⟩ := ih older
      exact ⟨before.trans (Nat.lt_succ_self n),delivery⟩
    cases event : r.events.get? n with
    | none => exact keep (by simpa only [inboxOccurrences,event] using entry)
    | some hit =>
      obtain ⟨a,t⟩ := hit
      cases a with
      | respond _ x => exact x.elim
      | invoke j x =>
        cases x
        exact keep (by simpa only [inboxOccurrences,event] using entry)
      | stop j =>
        exact keep (by simpa only [inboxOccurrences,event] using entry)
      | send e m =>
        exact keep (by simpa only [inboxOccurrences,event] using entry)
      | receive e m =>
        by_cases same : G.target e = i
        · simp only [inboxOccurrences,event,ite_eq_left same,List.mem_append,List.mem_singleton] at entry
          rcases entry with prior | fresh
          · exact keep prior
          · obtain ⟨rfl,rest⟩ := Prod.mk.inj fresh
            obtain ⟨port,rfl⟩ := Prod.mk.inj rest
            rw [port,G.reverse_reverse]
            exact ⟨Nat.lt_succ_self _,t,event,same⟩
        · exact keep (by simpa only [inboxOccurrences,event,ite_eq_right same] using entry)
      | internal j x =>
        cases x
        by_cases here : j = i
        · by_cases rotated : (t (.inl i)).inbox.length = (inboxOccurrences G r i n).length
          · simp only [inboxOccurrences,event,ite_eq_left here,ite_eq_left rotated,List.mem_append] at entry
            exact keep (entry.elim List.mem_of_mem_tail List.mem_of_mem_take)
          · simp only [inboxOccurrences,event,ite_eq_left here,ite_eq_right rotated] at entry
            exact keep (List.mem_of_mem_tail entry)
        · exact keep (by simpa only [inboxOccurrences,event,ite_eq_right here] using entry)

/-- The actual head has a positional delivery witness, even when a
different copy carries the same port and payload. -/
theorem inbox_head_occurrence_has_delivery
    (G : Links Node Port) {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {n i p msg tail}
    (head : (r.stateAt n (.inl i)).inbox = (p,msg) :: tail) :
    ∃ d < n, ∃ labels t, inboxOccurrences G r i n = (d,p,msg) :: labels ∧
      r.events.get? d = some (.receive (G.reverse p) msg,t) := by
  have erased := (inbox_occurrences_erase G run i n).trans head
  cases shape : inboxOccurrences G r i n with
  | nil => simp [shape] at erased
  | cons entry labels =>
    obtain ⟨d,e,m⟩ := entry
    rw [shape,List.map_cons] at erased
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.cons.inj erased).1
    obtain ⟨before,t,event,_⟩ := inbox_occurrence_label_is_delivery G
      (shape ▸ List.mem_cons_self ..)
    exact ⟨d,before,labels,t,rfl,event⟩


end DistributedAlgorithms.GHS.Protocol

