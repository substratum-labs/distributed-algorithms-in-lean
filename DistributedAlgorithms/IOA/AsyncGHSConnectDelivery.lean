import DistributedAlgorithms.IOA.AsyncGHSChannelOrder

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Port]
variable {G : Links Node Port}

/-- A Connect service that absorbs or issues a successor announcement.
The alternative path defers and leaves the packet available. -/
def CompletedConnect (ports : List Port) (w : Port → Nat) (s : State Port)
    (p : Port) (l : Nat) : Prop :=
  l < (wake ports w s).level ∨ (wake ports w s).status p ≠ .basic

private theorem defer_retains_connect {ports : List Port} {w : Port → Nat} {s : State Port}
    {p : Port} {l : Nat} (early : ¬ CompletedConnect ports w s p l) :
    (p,Packet.connect l) ∈ (receiveConnect ports w s p l).inbox := by
  have level : ¬ l < (wake ports w s).level := fun lower => early (Or.inl lower)
  have mark : (wake ports w s).status p = .basic := by
    by_contra marked
    exact early (Or.inr marked)
  unfold receiveConnect
  dsimp only
  rw [ite_eq_right level,ite_eq_left mark]
  exact List.mem_append_right _ (List.mem_cons_self ..)

private theorem local_connect_removal {i : Node} {s t : State Port} {a : Action Node Port}
    {p : Port} {l : Nat} (step : localStep G i s a t)
    (inbox : (p,Packet.connect l) ∈ s.inbox)
    (absent : (p,Packet.connect l) ∉ t.inbox) :
    ∃ tail, a = .internal i () ∧ s.inbox = (p,.connect l) :: tail ∧
      CompletedConnect (G.incident i) G.weight {s with inbox := tail} p l := by
  cases a with
  | respond _ x => exact x.elim
  | invoke j x =>
    cases x
    obtain ⟨_,rfl⟩ := step
    unfold wakeInput at absent
    split at absent
    · exact (absent inbox).elim
    · rw [wake_inbox] at absent
      exact (absent inbox).elim
  | stop =>
    obtain ⟨_,rfl⟩ := step
    exact (absent inbox).elim
  | receive =>
    obtain ⟨_,rfl⟩ := step
    exact (absent (List.mem_append_left _ inbox)).elim
  | send =>
    obtain ⟨_,_,_,_,rfl⟩ := step
    exact (absent inbox).elim
  | internal j x =>
    cases x
    obtain ⟨rfl,_,_,nonempty,_,rfl⟩ := step
    cases head : s.inbox with
    | nil => exact (nonempty head).elim
    | cons item tail =>
      obtain ⟨e,packet⟩ := item
      simp only [handle,head] at absent
      rw [head] at inbox
      rcases List.mem_cons.mp inbox with same | remaining
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
        refine ⟨tail,rfl,rfl,?_⟩
        by_contra defers
        exact absent (defer_retains_connect defers)
      · exact (absent ((dispatch_inbox_prefix _ _ {s with inbox := tail} _ _).subset remaining)).elim

variable [DecidableEq Node] {r : Path (Config Node Port) (Action Node Port)}

private theorem buffered_connect_removed (run : r.IsExecution (network G))
    {a b : Nat} {i : Node} {p : Port} {l : Nat} (earlier : a ≤ b)
    (queued : (p,Packet.connect l) ∈ (r.stateAt a (.inl i)).inbox)
    (absent : (p,Packet.connect l) ∉ (r.stateAt b (.inl i)).inbox) :
    ∃ h, a ≤ h ∧ h < b ∧ ∃ t tail, r.events.get? h = some (.internal i (),t) ∧
      (r.stateAt h (.inl i)).inbox = (p,.connect l) :: tail ∧
      CompletedConnect (G.incident i) G.weight {r.stateAt h (.inl i) with inbox := tail} p l := by
  induction earlier with
  | refl => exact (absent queued).elim
  | @step k prior ih =>
    by_cases old : (p,Packet.connect l) ∈ (r.stateAt k (.inl i)).inbox
    · cases event : r.events.get? k with
      | none => exact (absent (by simpa only [Path.stateAt,event] using old)).elim
      | some hit =>
        obtain ⟨act,t⟩ := hit
        have part : Participates (process G i) (r.stateAt k (.inl i)) act (t (.inl i)) :=
          (run.2 k act t event).2 (.inl i)
        have gone : (p,Packet.connect l) ∉ (t (.inl i)).inbox :=
          by simpa only [Path.stateAt,event] using absent
        unfold Participates at part
        split at part
        · exact (gone (part.symm ▸ old)).elim
        · obtain ⟨tail,rfl,head,completed⟩ := local_connect_removal part old gone
          exact ⟨k,prior,Nat.lt_succ_self k,t,tail,event,head,completed⟩
    · obtain ⟨h,first,last,witness⟩ := ih old
      exact ⟨h,first,last.trans (Nat.lt_succ_self k),witness⟩

/-- A delivered Connect is still buffered at observation, or an actual
nondeferring service consumed it between delivery and observation. -/
theorem received_connect_pending_or_completed (run : r.IsExecution (network G))
    {h n e l t} (received : r.events.get? h = some (.receive e (.connect l),t))
    (before : h < n) :
    let i := G.target e
    let p := G.reverse e
    (p,Packet.connect l) ∈ (r.stateAt n (.inl i)).inbox ∨
      ∃ k, h < k ∧ k < n ∧ ∃ u tail, r.events.get? k = some (.internal i (),u) ∧
        (r.stateAt k (.inl i)).inbox = (p,.connect l) :: tail ∧
        CompletedConnect (G.incident i) G.weight {r.stateAt k (.inl i) with inbox := tail} p l := by
  dsimp only
  by_cases buffered : (G.reverse e,Packet.connect l) ∈ (r.stateAt n (.inl (G.target e))).inbox
  · exact Or.inl buffered
  · right
    have part : Participates (process G (G.target e)) (r.stateAt h (.inl (G.target e)))
        (.receive e (.connect l)) (t (.inl (G.target e))) := (run.2 _ _ _ received).2 (.inl (G.target e))
    have applied : localStep G (G.target e) (r.stateAt h (.inl (G.target e)))
        (.receive e (.connect l)) (t (.inl (G.target e))) := by
      simpa [Participates,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener] using part
    obtain ⟨_,after⟩ := applied
    have inInbox : (G.reverse e,Packet.connect l) ∈ (r.stateAt (h+1) (.inl (G.target e))).inbox := by
      simp [Path.stateAt,received,after]
    obtain ⟨k,first,last,witness⟩ := buffered_connect_removed run before inInbox buffered
    exact ⟨k,first,last,witness⟩

omit [DecidableEq Node] in
private theorem wake_keeps_core (ports : List Port) (w : Port → Nat) (s : State Port) :
    (wake ports w s).core = s.core := by
  unfold wake
  split
  · split <;> rfl
  · rfl

private theorem completed_handler_reply {ports : List Port} {w : Port → Nat} {s : State Port}
    {p : Port} {l : Nat} (completed : CompletedConnect ports w s p l)
    (named : l < (wake ports w s).level → (wake ports w s).core ≠ none) :
    ∃ level core mode, (p,Packet.initiate level core mode) ∈ (receiveConnect ports w s p l).outbox ∧
      InitiateOrigin ports w s p (.connect l) p level core mode := by
  unfold receiveConnect
  dsimp only
  split
  · rename_i lower
    split
    · rename_i empty
      exact (named lower empty).elim
    · rename_i core name
      split
      · rename_i searching
        have origin := InitiateOrigin.absorb (p := p) lower name
        refine ⟨_,core,.searching,List.mem_append_right _ (List.mem_cons_self ..),?_⟩
        simpa only [ite_eq_left searching] using origin
      · rename_i settled
        have origin := InitiateOrigin.absorb (p := p) lower name
        refine ⟨_,core,.settled,List.mem_append_right _ (List.mem_cons_self ..),?_⟩
        simpa only [ite_eq_right settled] using origin
  · rename_i ready
    obtain lower | nonbasic := completed
    · exact (ready lower).elim
    · rw [ite_eq_right nonbasic]
      exact ⟨_,_,.searching,List.mem_append_right _ (List.mem_cons_self ..),
        .announce (Nat.le_of_not_gt ready) nonbasic⟩

/-- Every actual nondeferring Connect handler stages a reply on that direction,
with the absorption or successor-announcement metadata from its real prestate. -/
theorem completed_connect_stages_reply (run : r.IsExecution (network G))
    {n i p l t tail} (event : r.events.get? n = some (.internal i (),t))
    (head : (r.stateAt n (.inl i)).inbox = (p,.connect l) :: tail)
    (completed : CompletedConnect (G.incident i) G.weight
      {r.stateAt n (.inl i) with inbox := tail} p l) :
    ∃ level core mode, (p,Packet.initiate level core mode) ∈ (t (.inl i)).outbox ∧
      InitiateOrigin (G.incident i) G.weight {r.stateAt n (.inl i) with inbox := tail}
        p (.connect l) p level core mode := by
  let s : State Port := r.stateAt n (.inl i)
  let rest := {s with inbox := tail}
  have named (lower : l < (wake (G.incident i) G.weight rest).level) :
      (wake (G.incident i) G.weight rest).core ≠ none := by
    intro empty
    have coreless : s.core = none :=
      (wake_keeps_core (G.incident i) G.weight rest).symm.trans empty
    have zero := coreless_level_invariant.stateAt run n i coreless
    have sleeping : SleepingCore rest := sleeping_core_invariant.stateAt run n i
    have zeroAwake := (wake_coreless_level (ports := G.incident i) (w := G.weight)
      sleeping coreless zero).2
    rw [zeroAwake] at lower
    exact Nat.not_lt_zero _ lower
  rw [service_head_effect run.2 event head]
  exact completed_handler_reply completed named

/-- Once that process can service another packet, its reply to the
completed Connect has already been physically sent. -/
theorem completed_connect_reply_sent_before_next_service (run : r.IsExecution (network G))
    {j n i p l t tail u} (completedEvent : r.events.get? j = some (.internal i (),t))
    (head : (r.stateAt j (.inl i)).inbox = (p,.connect l) :: tail)
    (completed : CompletedConnect (G.incident i) G.weight
      {r.stateAt j (.inl i) with inbox := tail} p l)
    (before : j < n) (service : r.events.get? n = some (.internal i (),u)) :
    ∃ k, j < k ∧ k < n ∧ ∃ level core mode after,
      r.events.get? k = some (.send p (.initiate level core mode),after) ∧
      InitiateOrigin (G.incident i) G.weight {r.stateAt j (.inl i) with inbox := tail}
        p (.connect l) p level core mode := by
  obtain ⟨level,core,mode,queued,metadata⟩ :=
    completed_connect_stages_reply run completedEvent head completed
  have next : r.stateAt (j+1) = t := by simp only [Path.stateAt,completedEvent]
  have part : Participates (process G i) (r.stateAt n (.inl i)) (.internal i ()) (u (.inl i)) :=
    (run.2 n _ u service).2 (.inl i)
  have localMove : localStep G i (r.stateAt n (.inl i)) (.internal i ()) (u (.inl i)) := by
    simpa [Participates,process,PointToPoint.role,PointToPoint.control] using part
  have empty := localMove.2.2.2.2.1
  have still : (p,Packet.initiate level core mode) ∈ (r.stateAt (j+1) (.inl i)).outbox :=
    next.symm ▸ queued
  obtain ⟨k,earlier,last,after,event⟩ :=
    outgoing_disappearance_has_send run before still (by simp [empty])
  exact ⟨k,earlier,last,level,core,mode,after,event,metadata⟩

/-- The first delivered, relayed Initiate is preceded by a physically
delivered Connect on the same direction. At any observation after the
Initiate delivery, this Connect is either still buffered or has an actual
nondeferring service witness. -/
theorem first_received_relay_connect_status (run : r.IsExecution (network G))
    {d n : Nat} {e : Port} {l f : Nat} {m : Mode} {t : Config Node Port}
    (delivered : r.events.get? d = some (.receive e (.initiate l f m),t)) (observe : d ≤ n)
    (first : ∀ h < d, ∀ l' f' m' u,
      r.events.get? h ≠ some (.receive e (.initiate l' f' m'),u)) :
    ∃ k < d, ∃ v, r.events.get? k = some (.send e (.initiate l f m),v) ∧
      ∃ j < k, ∃ u p packet tail, r.events.get? j = some (.internal (G.source e) (),u) ∧
        (r.stateAt j (.inl (G.source e))).inbox = (p,packet) :: tail ∧
        InitiateOrigin (G.incident (G.source e)) G.weight
          {r.stateAt j (.inl (G.source e)) with inbox := tail} p packet e l f m ∧
        (∀ l' f' m', packet = .initiate l' f' m' →
          ∃ h < d, ∃ level w, r.events.get? h = some (.receive e (.connect level),w) ∧
            ((G.reverse e,Packet.connect level) ∈ (r.stateAt n (.inl (G.target e))).inbox ∨
              ∃ a, h < a ∧ a < n ∧ ∃ q rest, r.events.get? a = some (.internal (G.target e) (),q) ∧
                (r.stateAt a (.inl (G.target e))).inbox = (G.reverse e,.connect level) :: rest ∧
                CompletedConnect (G.incident (G.target e)) G.weight
                  {r.stateAt a (.inl (G.target e)) with inbox := rest} (G.reverse e) level)) := by
  obtain ⟨k,sentBefore,v,sent,j,generationBefore,u,p,packet,tail,generated,head,origin,relay⟩ :=
    first_received_initiate_has_relay_prefix run delivered first
  refine ⟨k,sentBefore,v,sent,j,generationBefore,u,p,packet,tail,generated,head,origin,?_⟩
  intro l' f' m' actual
  obtain ⟨h,earlier,level,w,connectReceive⟩ := relay l' f' m' actual
  exact ⟨h,earlier,level,w,connectReceive,received_connect_pending_or_completed run connectReceive
    (earlier.trans_le observe)⟩


end DistributedAlgorithms.GHS.Protocol

