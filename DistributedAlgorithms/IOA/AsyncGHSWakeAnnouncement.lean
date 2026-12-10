import DistributedAlgorithms.IOA.AsyncGHSFirstZeroAnnouncement

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

omit [DecidableEq Node] in
private theorem local_head_stays_or_is_sent
    {i : Node} {s t : State Port} {action : Action Node Port} {p payload tail}
    (move : localStep G i s action t)
    (head : s.outbox = (p,payload) :: tail) :
    (∃ rest, t.outbox = (p,payload) :: rest) ∨ action = .send p payload := by
  cases action with
  | respond _ impossible => exact impossible.elim
  | invoke j input =>
    cases input
    obtain ⟨_,rfl⟩ := move
    unfold wakeInput
    split
    · exact Or.inl ⟨tail,head⟩
    · unfold wake
      split
      · split
        · exact Or.inl ⟨tail,head⟩
        · exact Or.inl ⟨_,by simp only [emit,select,head,List.cons_append]; rfl⟩
      · exact Or.inl ⟨tail,head⟩
  | internal j input =>
    cases input
    exact (List.cons_ne_nil _ _ (head.symm.trans move.2.2.2.2.1)).elim
  | stop | receive =>
    obtain ⟨_,rfl⟩ := move
    exact Or.inl ⟨tail,head⟩
  | send q msg =>
    obtain ⟨_,_,rest,front,_⟩ := move
    have same := (List.cons.inj (front.symm.trans head)).1
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
    exact Or.inr rfl

/-- A staged head remains at the head until its own physical send. -/
theorem outbox_head_stays_or_has_earlier_send
    (run : r.IsExecution (network G)) {i m n p payload tail}
    (before : m ≤ n)
    (head : (r.stateAt m (.inl i)).outbox = (p,payload) :: tail) :
    (∃ rest, (r.stateAt n (.inl i)).outbox = (p,payload) :: rest) ∨
    (∃ c, m ≤ c ∧ c < n ∧ ∃ t, r.events.get? c = some (.send p payload,t)) := by
  induction before with
  | refl => exact Or.inl ⟨tail,head⟩
  | @step k prior ih =>
    rcases ih with ⟨rest,front⟩ | ⟨c,start,earlier,t,sent⟩
    · cases event : r.events.get? k with
      | none => exact Or.inl ⟨rest,by simpa only [Path.stateAt,event] using front⟩
      | some value =>
        obtain ⟨action,t⟩ := value
        have part := (run.2 k action t event).2 (.inl i)
        change Participates (process G i) (r.stateAt k (.inl i)) action (t (.inl i)) at part
        have after : r.stateAt (k+1) = t := by simp only [Path.stateAt,event]
        unfold Participates at part
        split at part
        · exact Or.inl ⟨rest,after.symm ▸ (congrArg (fun s : State Port => s.outbox) part).trans front⟩
        · rcases local_head_stays_or_is_sent part front with ⟨left,still⟩ | rfl
          · exact Or.inl ⟨left,after.symm ▸ still⟩
          · exact Or.inr ⟨k,prior,Nat.lt_succ_self k,t,event⟩
    · exact Or.inr ⟨c,start,earlier.trans (Nat.lt_succ_self k),t,sent⟩

/-- The wake edge and the successor announcement are staged in this
order when the announcement service itself wakes a sleeping endpoint. -/
theorem CoreAnnouncementAt.sleeping_stages_connect_first
    (run : r.IsExecution (network G)) {a p l}
    (announcement : CoreAnnouncementAt G r p a l)
    (asleep : (r.stateAt a (.inl (G.source p))).phase = .asleep) :
    (r.stateAt (a+1) (.inl (G.source p))).outbox =
      [(p,.connect 0),(p,.initiate 1 (G.weight p) .searching)] := by
  have quiet := sleeping_quiet_at run a (G.source p) asleep
  have cases := announcement.prestate_cases run
  rcases cases with branch | ⟨rejected,_⟩ | ⟨basic,_,leastPort,_⟩
  · have conflict := (quiet.2.2 p).symm.trans branch
    cases conflict
  · have conflict := (quiet.2.2 p).symm.trans rejected
    cases conflict
  · obtain ⟨k,tail,t,event,head,marked,ready,rank⟩ := announcement
    have effect := service_head_effect run.2 event head
    have post : r.stateAt (a+1) = t := by simp only [Path.stateAt,event]
    rw [post,effect]
    change (receiveConnect (G.incident (G.source p)) G.weight
      {r.stateAt a (.inl (G.source p)) with inbox := tail} p k).outbox = _
    simp [receiveConnect,wake,asleep,leastPort,select,emit,Function.update,quiet.1]

/-- A physical Initiate after a sleeping announcement cannot
overtake the wake Connect at the head of the same outbox. -/
theorem CoreAnnouncementAt.sleeping_connect_sent_before_request
    (run : r.IsExecution (network G)) {a p l n core mode t}
    (announcement : CoreAnnouncementAt G r p a l)
    (asleep : (r.stateAt a (.inl (G.source p))).phase = .asleep)
    (before : a < n)
    (sent : r.events.get? n = some (.send p (.initiate l core mode),t)) :
    ∃ c, a < c ∧ c < n ∧ ∃ u, r.events.get? c = some (.send p (.connect 0),u) := by
  have staged := announcement.sleeping_stages_connect_first run asleep
  rcases outbox_head_stays_or_has_earlier_send run before staged with ⟨tail,head⟩ | earlier
  · let i := G.source p
    have part : Participates (process G i) (r.stateAt n (.inl i))
        (.send p (.initiate l core mode)) (t (.inl i)) := (run.2 n _ t sent).2 (.inl i)
    have step : localStep G i (r.stateAt n (.inl i))
        (.send p (.initiate l core mode)) (t (.inl i)) := by
      simpa [Participates,process,PointToPoint.role,PointToPoint.control,i] using part
    obtain ⟨_,_,rest,front,_⟩ := step
    have impossible := congrArg Prod.snd (List.cons.inj (front.symm.trans head)).1
    cases impossible
  · exact earlier

/-- A request staged during wake inherits the same earlier peer
Connect service classification as an already-Branch announcement. -/
theorem ReportDebitOccurrence.sleeping_successor_service_cases
    {i n} (debit : ReportDebitOccurrence G r i n) (epoch : DebitRequestEpoch debit)
    (run : r.IsExecution (network G)) {a}
    (announcement : CoreAnnouncementAt G r debit.port a epoch.level)
    (stageBefore : a < epoch.requestSend)
    (asleep : (r.stateAt a (.inl (G.source debit.port))).phase = .asleep) :
    EarlierConnectServiceCases debit epoch := by
  obtain ⟨_,_,before,_,sent⟩ :=
    announcement.sleeping_connect_sent_before_request run asleep stageBefore epoch.sendEvent
  exact debit.earlier_connect_service_cases epoch run before sent


end DistributedAlgorithms.GHS.Protocol

