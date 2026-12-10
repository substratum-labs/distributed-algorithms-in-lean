import DistributedAlgorithms.IOA.AsyncGHSReportEpochCollision

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]

/-- A physical searching Initiate that consumes a counted queued
request at its sender's actual level. -/
def CountedSearchSend {G : Links Node Port} (r : Path (Config Node Port) (Action Node Port))
    (i : Node) (n : Nat) : Prop :=
  ∃ p l f t, r.events.get? n = some (.send p (.initiate l f .searching),t) ∧
    G.source p = i ∧ l = (r.stateAt n (.inl i)).level

/-- An actual nonparent Report service, including at a zero counter. -/
def ChildReportDebit (r : Path (Config Node Port) (Action Node Port))
    (i : Node) (n : Nat) : Prop :=
  ∃ p v t tail, r.events.get? n = some (.internal i (),t) ∧
    (r.stateAt n (.inl i)).inbox = (p,.report v) :: tail ∧
    (r.stateAt n (.inl i)).parent ≠ some p

private def queuedSearchCount (s : State Port) : Nat :=
  s.outbox.countP (childSearchAt s.level)

omit [DecidableEq Node] in
private theorem report_debit_eq_one_iff (s : State Port) (p : Port) (msg : Packet) :
    reportDebit s p msg = 1 ↔ ∃ v, msg = .report v ∧ s.parent ≠ some p := by
  cases msg <;> simp [reportDebit]

omit [DecidableEq Node] [DecidableEq Port] in
private theorem child_search_true_iff (m : Packet) (p : Port) (level : Nat) :
    childSearchAt level (p,m) = true ↔ ∃ f, m = .initiate level f .searching := by
  cases m with
  | initiate l f mode => cases mode <;> simp [childSearchAt]
  | connect | test | accept | reject | report | changeRoot => simp [childSearchAt]

omit [DecidableEq Node] in
private theorem service_report_debit_indicator
    {r : Path (Config Node Port) (Action Node Port)} {n i t p m tail}
    (event : r.events.get? n = some (.internal i (),t))
    (head : (r.stateAt n (.inl i)).inbox = (p,m) :: tail)
    [Decidable (ChildReportDebit r i n)] :
    reportDebit (r.stateAt n (.inl i)) p m = if ChildReportDebit r i n then 1 else 0 := by
  split
  · rename_i debit
    obtain ⟨q,v,u,rest,_,front,nonparent⟩ := debit
    obtain ⟨port,payload⟩ := Prod.mk.inj (List.cons.inj (head.symm.trans front)).1
    subst q
    exact (report_debit_eq_one_iff ..).2 ⟨v,payload,nonparent⟩
  · rename_i absent
    cases m with
    | report v =>
      have parent : (r.stateAt n (.inl i)).parent = some p := by
        by_contra nonparent
        exact absent ⟨p,v,t,tail,event,head,nonparent⟩
      simp [reportDebit,parent]
    | connect | initiate | test | accept | reject | changeRoot => rfl

omit [DecidableEq Node] [DecidableEq Port] in
private theorem send_search_indicator {G : Links Node Port}
    {r : Path (Config Node Port) (Action Node Port)} {n i t p msg}
    (event : r.events.get? n = some (.send p msg,t)) (owner : G.source p = i)
    [Decidable (CountedSearchSend (G := G) r i n)] :
    (if childSearchAt (r.stateAt n (.inl i)).level (p,msg) then 1 else 0) =
      if CountedSearchSend (G := G) r i n then 1 else 0 := by
  have corresponds : childSearchAt (r.stateAt n (.inl i)).level (p,msg) = true ↔
      CountedSearchSend (G := G) r i n := by
    rw [child_search_true_iff]
    constructor
    · rintro ⟨f,rfl⟩
      exact ⟨p,_,f,t,event,owner,rfl⟩
    · rintro ⟨q,l,f,u,got,_,level⟩
      have sameAction := congrArg Prod.fst (Option.some.inj (event.symm.trans got))
      exact ⟨f,(PointToPoint.Action.send.inj sameAction).2.trans
        (congrArg (fun k => Packet.initiate k f .searching) level)⟩
  by_cases yes : CountedSearchSend (G := G) r i n
  · simp only [ite_eq_left yes,ite_eq_left (corresponds.mpr yes)]
  · simp only [ite_eq_right yes,ite_eq_right (fun proof => yes (corresponds.mp proof))]

/-- The local counter plus spent physical Reports balances physically
sent and still-queued requests across each legal step with sufficient
credit for its debit. -/
private theorem report_balance_step {G : Links Node Port}
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {n i a t}
    (event : r.events.get? n = some (a,t))
    (positive : ChildReportDebit r i n → 0 < (r.stateAt n (.inl i)).reportsDue)
    [Decidable (ChildReportDebit r i n)] [Decidable (CountedSearchSend (G := G) r i n)] :
    (t (.inl i)).reportsDue + (if ChildReportDebit r i n then 1 else 0) +
      queuedSearchCount (r.stateAt n (.inl i)) =
      (r.stateAt n (.inl i)).reportsDue + (if CountedSearchSend (G := G) r i n then 1 else 0) +
        queuedSearchCount (t (.inl i)) := by
  have part : Participates (process G i) (r.stateAt n (.inl i)) a (t (.inl i)) :=
    (run.2 n a t event).2 (.inl i)
  unfold Participates at part
  split at part
  · rename_i absent
    have noDebit : ¬ ChildReportDebit r i n := by
      intro has
      obtain ⟨p,v,u,tail,localService,_,_⟩ := has
      have localAction := congrArg Prod.fst (Option.some.inj (event.symm.trans localService))
      dsimp only at localAction
      rw [localAction] at absent
      simp [process,PointToPoint.role,PointToPoint.control] at absent
    have noSend : ¬ CountedSearchSend (G := G) r i n := by
      intro has
      obtain ⟨p,l,f,u,physical,owner,_⟩ := has
      have localAction := congrArg Prod.fst (Option.some.inj (event.symm.trans physical))
      dsimp only at localAction
      rw [localAction] at absent
      simp [process,PointToPoint.role,PointToPoint.control,owner] at absent
    simp [part,noDebit,noSend]
  · have move : localStep G i (r.stateAt n (.inl i)) a (t (.inl i)) := part
    have noDebit (notInternal : a ≠ .internal i ()) : ¬ ChildReportDebit r i n := by
      rintro ⟨p,v,u,tail,localService,_,_⟩
      exact notInternal (congrArg Prod.fst (Option.some.inj (event.symm.trans localService)))
    have noSend (notSend : ∀ p l f, a ≠ .send p (.initiate l f .searching)) :
        ¬ CountedSearchSend (G := G) r i n := by
      rintro ⟨p,l,f,u,physical,_,_⟩
      exact notSend p l f (congrArg Prod.fst (Option.some.inj (event.symm.trans physical)))
    cases a with
    | respond _ x => exact x.elim
    | invoke j x =>
      cases x
      have noD := noDebit (by simp)
      have noS := noSend (by simp)
      rw [move.2]
      simp only [ite_eq_right noD,ite_eq_right noS,Nat.add_zero]
      let s : State Port := r.stateAt n (.inl i)
      change (wakeInput G i s).reportsDue + queuedSearchCount s =
        s.reportsDue + queuedSearchCount (wakeInput G i s)
      unfold wakeInput
      split
      · rfl
      · have wakeBalance (localState : State Port)
            (empty : localState.phase = .asleep → localState.outbox = [])
            (owing : localState.phase = .asleep → localState.reportsDue = 0) :
            (wake (G.incident i) G.weight localState).reportsDue + queuedSearchCount localState =
              localState.reportsDue + queuedSearchCount (wake (G.incident i) G.weight localState) := by
          by_cases asleep : localState.phase = .asleep
          · unfold wake
            rw [ite_eq_left asleep]
            split <;> simp [queuedSearchCount,empty asleep,owing asleep,emit,select,childSearchAt]
          · simp only [wake,ite_eq_right asleep]
        exact wakeBalance s (fun asleep => (sleeping_quiet_at run n i asleep).1)
          (sleeping_reports_due_zero run n i)
    | stop j =>
      have noD := noDebit (by simp)
      have noS := noSend (by simp)
      rw [move.2]
      simp only [ite_eq_right noD,ite_eq_right noS,Nat.add_zero]
      rfl
    | receive p msg =>
      have noD := noDebit (by simp)
      have noS := noSend (by simp)
      rw [move.2]
      simp only [ite_eq_right noD,ite_eq_right noS,Nat.add_zero]
      rfl
    | send p msg =>
      obtain ⟨owner,_,list,front,after⟩ := move
      have noD := noDebit (by simp)
      have indicator := send_search_indicator event owner
      rw [after,← indicator]
      simp only [ite_eq_right noD,Nat.add_zero,queuedSearchCount,front,List.countP_cons,Nat.add_assoc]
      congr 1
      omega
    | internal j x =>
      cases x
      obtain ⟨rfl,_,_,nonempty,empty,_⟩ := move
      have noS := noSend (by simp)
      cases head : (r.stateAt n (.inl j)).inbox with
      | nil => exact (nonempty head).elim
      | cons entry tail =>
        obtain ⟨p,m⟩ := entry
        have effect := service_report_counter_balance run event head
        dsimp only at effect
        have indicator := service_report_debit_indicator event head
        simp only [queuedSearchCount,empty,List.countP_nil,ite_eq_right noS,Nat.add_zero]
        split
        · rename_i debit
          rw [ite_eq_left debit] at indicator
          rw [effect,indicator]
          have nonzero := positive debit
          omega
        · rename_i noDebit
          rw [ite_eq_right noDebit] at indicator
          rw [effect,indicator]
          omega


private noncomputable def eventsBefore (P : Nat → Prop) (n : Nat) : Finset Nat := by
  classical
  exact (Finset.range n).filter P

private theorem mem_eventsBefore {P : Nat → Prop} {n j : Nat} :
    j ∈ eventsBefore P n ↔ j < n ∧ P j := by
  classical
  simp [eventsBefore]

private theorem card_eventsBefore_succ (P : Nat → Prop) (n : Nat)
    [DecidablePred P] :
    (eventsBefore P (n+1)).card = (eventsBefore P n).card + if P n then 1 else 0 := by
  classical
  have fresh : n ∉ eventsBefore P n := fun older => (Nat.lt_irrefl n) (mem_eventsBefore.mp older).1
  unfold eventsBefore at fresh ⊢
  rw [Finset.range_add_one,Finset.filter_insert]
  by_cases now : P n
  · simp [now,Finset.card_insert_of_notMem fresh]
  · simp [now]

/-- Before the first underflow, the actual counter plus the number of
processed debits equals the count of sent and still-staged requests. -/
theorem report_counter_balance_before_underflow
    {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) (i : Node) (n : Nat)
    (positive : ∀ j < n, ChildReportDebit r i j → 0 < (r.stateAt j (.inl i)).reportsDue) :
    (r.stateAt n (.inl i)).reportsDue + (eventsBefore (ChildReportDebit r i) n).card =
      (eventsBefore (CountedSearchSend (G := G) r i) n).card +
        queuedSearchCount (r.stateAt n (.inl i)) := by
  classical
  induction n with
  | zero =>
    have initialized : r.start (.inl i) = initial := run.1 (.inl i)
    simp [Path.stateAt,initialized,initial,eventsBefore,queuedSearchCount]
  | succ k ih =>
    have prior := ih (fun j before => positive j (before.trans (Nat.lt_succ_self k)))
    rw [card_eventsBefore_succ,card_eventsBefore_succ]
    cases event : r.events.get? k with
    | none =>
      have noD : ¬ ChildReportDebit r i k := by
        rintro ⟨p,v,t,tail,earlier,_,_⟩
        simp [event] at earlier
      have noS : ¬ CountedSearchSend (G := G) r i k := by
        rintro ⟨p,l,f,t,earlier,_,_⟩
        simp [event] at earlier
      simpa only [Path.stateAt,event,ite_eq_right noD,ite_eq_right noS,Nat.add_zero] using prior
    | some hit =>
      obtain ⟨a,t⟩ := hit
      have balance := report_balance_step run event (positive k (Nat.lt_succ_self k))
      simp only [Path.stateAt,event]
      omega

/-- The precise request of a Report debit is an earlier physical send
counted at this same process. This is an obligation for the actual
model: successor announcements and settled waves are not counted. -/
structure CountedDebitOrigin (G : Links Node Port)
    (r : Path (Config Node Port) (Action Node Port)) (i : Node) (n : Nat) where
  debit : ReportDebitOccurrence G r i n
  epoch : DebitRequestEpoch debit
  counted : CountedSearchSend (G := G) r i epoch.requestSend
  before : epoch.requestSend < n

private theorem ReportDebitOccurrence.isChildDebit
    {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)} {i n}
    (debit : ReportDebitOccurrence G r i n) (run : r.IsExecution (network G)) :
    ChildReportDebit r i n := by
  have erased := inbox_occurrences_erase G run i n
  rw [debit.head,List.map_cons] at erased
  exact ⟨debit.port,debit.value,debit.serviceState,_,debit.serviceEvent,erased.symm,debit.nonparent⟩

/-- Counted origins for all actual debits rule out the first zero
counter, provided probe accounting is valid. A repeated credited
physical request before that first zero would force an even earlier
zero debit at the corresponding responder. -/
theorem counted_origins_exclude_zero_debit
    {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G))
    {n i}
    (counts : ∀ k < n, ProbeMessageInvariant G (r.stateAt k))
    (origins : ∀ i k, k ≤ n → ChildReportDebit r i k → Nonempty (CountedDebitOrigin G r i k))
    (actual : ChildReportDebit r i n) :
    0 < (r.stateAt n (.inl i)).reportsDue := by
  classical
  induction n using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    by_contra! zero
    let debits := eventsBefore (ChildReportDebit r i) (n+1)
    let requests := eventsBefore (CountedSearchSend (G := G) r i) n
    let getOrigin (j : Nat) (mem : j ∈ debits) : CountedDebitOrigin G r i j :=
      Classical.choice (origins i j (Nat.le_of_lt_succ (mem_eventsBefore.mp mem).1) (mem_eventsBefore.mp mem).2)
    let request (j : Nat) : Nat :=
      if mem : j ∈ debits then (getOrigin j mem).epoch.requestSend else 0
    have maps : Set.MapsTo request (debits : Set Nat) (requests : Set Nat) := by
      intro j mem
      change j ∈ debits at mem
      have earlier : j ≤ n := Nat.le_of_lt_succ (mem_eventsBefore.mp mem).1
      change request j ∈ requests
      simp only [request,dite_eq_left mem]
      exact mem_eventsBefore.mpr ⟨(getOrigin j mem).before.trans_le earlier,(getOrigin j mem).counted⟩
    have injective : (debits : Set Nat).InjOn request := by
      intro j first k second same
      change j ∈ debits at first
      change k ∈ debits at second
      unfold request at same
      simp only [dite_eq_left first,dite_eq_left second] at same
      have noShare {a b : Nat} (memA : a ∈ debits) (memB : b ∈ debits) (order : a < b)
          (equal : (getOrigin a memA).epoch.requestSend = (getOrigin b memB).epoch.requestSend) :
          False := by
        let x := getOrigin a memA
        let y := getOrigin b memB
        obtain ⟨c,older,actor,noCredit,⟨debit⟩⟩ :=
          repeated_request_debit_requires_earlier_zero_debit run order x.debit y.debit
            x.epoch y.epoch equal (fun c past => counts c
              (past.trans_le (Nat.le_of_lt_succ (mem_eventsBefore.mp memB).1)))
        have olderThanFirst : c < n := older.trans_le (Nat.le_of_lt_succ (mem_eventsBefore.mp memB).1)
        have credit := ih c olderThanFirst (fun k before => counts k (before.trans olderThanFirst))
          (fun x k bound => origins x k (bound.trans olderThanFirst.le)) (debit.isChildDebit run)
        exact (Nat.ne_of_gt credit) noCredit
      rcases lt_trichotomy j k with order | equal | order
      · exact (noShare first second order same).elim
      · exact equal
      · exact (noShare second first order same.symm).elim
    have enough := Finset.card_le_card_of_injOn request maps injective
    have balance := report_counter_balance_before_underflow run i n
      (fun j before debit => ih j before (fun k prior => counts k (prior.trans before))
        (fun x k bound => origins x k (bound.trans before.le)) debit)
    change (eventsBefore (ChildReportDebit r i) (n+1)).card ≤
      (eventsBefore (CountedSearchSend (G := G) r i) n).card at enough
    rw [card_eventsBefore_succ,ite_eq_left actual] at enough
    omega


/-- If the numerical report counter is zero at a debit, then some
debit in the prefix returns a Report whose exact parent installation
came from a settled Initiate or a successor-level announcement.
The probe count invariant is required only before the observed debit. -/
theorem zero_debit_has_earlier_uncounted_request
    {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {n i}
    (counts : ∀ k < n, ProbeMessageInvariant G (r.stateAt k))
    (actual : ChildReportDebit r i n)
    (zero : (r.stateAt n (.inl i)).reportsDue = 0) :
    ∃ j ≤ n, ∃ x, ∃ debit : ReportDebitOccurrence G r x j,
      ∃ epoch : DebitRequestEpoch debit,
        epoch.mode = .settled ∨ epoch.level =
          (r.stateAt epoch.requestSend (.inl x)).level + 1 := by
  classical
  by_contra! noUncounted
  have origins x j (earlier : j ≤ n) (debited : ChildReportDebit r x j) :
      Nonempty (CountedDebitOrigin G r x j) := by
    obtain ⟨p,v,t,tail,event,head,parent⟩ := debited
    obtain ⟨debit⟩ := nonparent_report_has_debit_occurrence run event head parent
    obtain ⟨epoch⟩ := debit.has_request_epoch run
    have physical := debit.head ▸ List.mem_cons_self (a := (debit.deliveredAt,debit.port,Packet.report debit.value))
      (l := debit.labels)
    have owner := (inbox_occurrence_label_is_delivery G physical).2
    obtain ⟨_,_,deliveredHere⟩ := owner
    have source : G.source debit.port = x := (G.target_reverse _).symm.trans deliveredHere
    rcases noUncounted j earlier x debit epoch with ⟨notSettled,notSuccessor⟩
    cases mode : epoch.mode with
    | settled => exact (notSettled mode).elim
    | searching =>
      have sent := epoch.sendEvent
      rw [mode] at sent
      rcases sent_initiate_has_sender_level_or_successor run sent with exactLevel | successor
      · have exactSender : epoch.level = (r.stateAt epoch.requestSend (.inl x)).level := by
          rwa [source] at exactLevel
        exact ⟨⟨debit,epoch,⟨debit.port,epoch.level,epoch.core,epoch.sendState,sent,source,exactSender⟩,
          epoch.beforeDelivery.trans (epoch.beforeInstallation.trans
            (epoch.beforeReport.trans (debit.sendBeforeDelivery.trans debit.deliveryBeforeService)))⟩⟩
      · rw [source] at successor
        exact (notSuccessor successor).elim
  exact (Nat.ne_of_gt (counted_origins_exclude_zero_debit run counts origins actual)) zero


/-- A globally first zero debit with valid earlier probe accounting
requires either an uncounted successor announcement or a settled
installation that inherited a live probe or report count. -/
theorem first_zero_debit_requires_uncovered_origin
    {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {n i}
    (counts : ∀ k < n, ProbeMessageInvariant G (r.stateAt k))
    (previous : ∀ k < n, ∀ x, ChildReportDebit r x k →
      0 < (r.stateAt k (.inl x)).reportsDue)
    (actual : ChildReportDebit r i n)
    (zero : (r.stateAt n (.inl i)).reportsDue = 0) :
    ∃ j ≤ n, ∃ x, ∃ debit : ReportDebitOccurrence G r x j,
      ∃ epoch : DebitRequestEpoch debit,
        epoch.level = (r.stateAt epoch.requestSend (.inl x)).level + 1 ∨
        (epoch.mode = .settled ∧
          ((r.stateAt epoch.installation (.inl (G.target debit.port))).reportsDue ≠ 0 ∨
            (r.stateAt epoch.installation (.inl (G.target debit.port))).testing ≠ none)) := by
  classical
  obtain ⟨j,earlier,x,debit,epoch,settled | successor⟩ :=
    zero_debit_has_earlier_uncounted_request run counts actual zero
  · refine ⟨j,earlier,x,debit,epoch,Or.inr ⟨settled,?_⟩⟩
    by_contra! quiet
    have source := G.source_reverse debit.port
    have install := epoch.installationEvent
    rw [← source] at install
    have head := (inbox_occurrences_erase G run (G.target debit.port) epoch.installation).symm
    rw [epoch.installationHead,List.map_cons,settled,← source] at head
    have sentBefore : debit.sentAt < n :=
      (debit.sendBeforeDelivery.trans debit.deliveryBeforeService).trans_le earlier
    have owed := quiet.1
    have test := quiet.2
    have stable := epoch.stable
    rw [← source] at owed test stable
    obtain ⟨k,_,before,empty,⟨prior⟩⟩ :=
      quiet_settled_installation_report_requires_zero_debit run install head owed test debit.sendEvent
        epoch.beforeReport stable (fun k _ older => counts k (older.trans sentBefore))
    exact (Nat.ne_of_gt (previous k (before.trans sentBefore) _ (prior.isChildDebit run))) empty
  · exact ⟨j,earlier,x,debit,epoch,Or.inl successor⟩


/-- When the receiver has zero outstanding reports, each earlier counted
physical search request has an ordinal-matched debit. Exact counted
origins and probe accounting are required throughout the prefix. -/
theorem counted_request_has_debit_at_zero
    {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {n i a}
    (counts : ∀ k < n, ProbeMessageInvariant G (r.stateAt k))
    (origins : ∀ actor j, j < n → ChildReportDebit r actor j →
      Nonempty (CountedDebitOrigin G r actor j))
    (zero : (r.stateAt n (.inl i)).reportsDue = 0)
    (sent : CountedSearchSend (G := G) r i a) (before : a < n) :
    ∃ j < n, ∃ origin : CountedDebitOrigin G r i j, origin.epoch.requestSend = a := by
  classical
  have positive (actor : Node) (j : Nat) (past : j < n) (actual : ChildReportDebit r actor j) :
      0 < (r.stateAt j (.inl actor)).reportsDue :=
    counted_origins_exclude_zero_debit run
      (fun k earlier => counts k (earlier.trans past))
      (fun x k earlier => origins x k (earlier.trans_lt past)) actual
  let debits := eventsBefore (ChildReportDebit r i) n
  let requests := eventsBefore (CountedSearchSend (G := G) r i) n
  let getOrigin (j : Nat) (mem : j ∈ debits) : CountedDebitOrigin G r i j :=
    Classical.choice (origins i j (mem_eventsBefore.mp mem).1 (mem_eventsBefore.mp mem).2)
  let request (j : Nat) : Nat :=
    if mem : j ∈ debits then (getOrigin j mem).epoch.requestSend else 0
  have injective : (debits : Set Nat).InjOn request := by
    have noShare {j k} (first : j ∈ debits) (second : k ∈ debits) (order : j < k)
        (same : (getOrigin j first).epoch.requestSend = (getOrigin k second).epoch.requestSend) :
        False := by
      let x := getOrigin j first
      let y := getOrigin k second
      have kBefore : k < n := (mem_eventsBefore.mp second).1
      obtain ⟨c,older,actor,noCredit,⟨debit⟩⟩ :=
        repeated_request_debit_requires_earlier_zero_debit run order x.debit y.debit
          x.epoch y.epoch same (fun c past => counts c (past.trans kBefore))
      exact (Nat.ne_of_gt (positive actor c (older.trans kBefore) (debit.isChildDebit run))) noCredit
    intro j first k second same
    change j ∈ debits at first
    change k ∈ debits at second
    simp only [request,dite_eq_left first,dite_eq_left second] at same
    rcases lt_trichotomy j k with order | equal | order
    · exact (noShare first second order same).elim
    · exact equal
    · exact (noShare second first order same.symm).elim
  by_contra missing
  have maps : Set.MapsTo request (debits : Set Nat) (requests.erase a : Set Nat) := by
    intro j mem
    change j ∈ debits at mem
    have past : j < n := (mem_eventsBefore.mp mem).1
    change request j ∈ requests.erase a
    simp only [request,dite_eq_left mem,Finset.mem_erase]
    exact ⟨fun equal => missing ⟨j,past,getOrigin j mem,equal⟩,
      mem_eventsBefore.mpr ⟨(getOrigin j mem).before.trans past,(getOrigin j mem).counted⟩⟩
  have upper := Finset.card_le_card_of_injOn request maps injective
  have present : a ∈ requests := mem_eventsBefore.mpr ⟨before,sent⟩
  have strict := Finset.card_erase_lt_of_mem present
  have balance := report_counter_balance_before_underflow run i n (positive i)
  rw [zero,Nat.zero_add] at balance
  change debits.card = requests.card + _ at balance
  omega



end DistributedAlgorithms.GHS.Protocol

