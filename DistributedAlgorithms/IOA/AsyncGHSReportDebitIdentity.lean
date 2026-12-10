import DistributedAlgorithms.IOA.AsyncGHSInboxOccurrences

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]

/-- List of delivery event numbers of the actual inbox occurrences. -/
def inboxDeliveryLabels (G : Links Node Port)
    (r : Path (Config Node Port) (Action Node Port)) (i : Node) (n : Nat) : List Nat :=
  (inboxOccurrences G r i n).map Prod.fst

omit [DecidableEq Port] in
theorem inbox_delivery_label_precedes_observation
    (G : Links Node Port) {r : Path (Config Node Port) (Action Node Port)} {n i d}
    (present : d ∈ inboxDeliveryLabels G r i n) : d < n := by
  obtain ⟨entry,mem,eq⟩ := List.mem_map.mp present
  obtain ⟨_,p,msg⟩ := entry
  subst d
  exact (inbox_occurrence_label_is_delivery G mem).1

omit [DecidableEq Port] in
private theorem labels_subset_or_new
    (G : Links Node Port) {r : Path (Config Node Port) (Action Node Port)} {n i d}
    (present : d ∈ inboxDeliveryLabels G r i (n+1)) :
    d ∈ inboxDeliveryLabels G r i n ∨ d = n := by
  cases event : r.events.get? n with
  | none => exact Or.inl (by simpa only [inboxDeliveryLabels,inboxOccurrences,event] using present)
  | some hit =>
    obtain ⟨a,t⟩ := hit
    cases a with
    | respond _ x => exact x.elim
    | invoke j x =>
      cases x
      exact Or.inl (by simpa only [inboxDeliveryLabels,inboxOccurrences,event] using present)
    | stop j =>
      exact Or.inl (by simpa only [inboxDeliveryLabels,inboxOccurrences,event] using present)
    | send e msg =>
      exact Or.inl (by simpa only [inboxDeliveryLabels,inboxOccurrences,event] using present)
    | receive e msg =>
      by_cases target : G.target e = i
      · simpa only [inboxDeliveryLabels,inboxOccurrences,event,ite_eq_left target,
          List.map_append,List.map_cons,List.map_nil,List.mem_append,List.mem_singleton] using present
      · exact Or.inl (by simpa only [inboxDeliveryLabels,inboxOccurrences,event,ite_eq_right target] using present)
    | internal j x =>
      cases x
      by_cases owner : j = i
      · by_cases rotated : (t (.inl i)).inbox.length = (inboxOccurrences G r i n).length
        · simp only [inboxDeliveryLabels,inboxOccurrences,event,ite_eq_left owner,ite_eq_left rotated,
            List.map_append,List.map_tail,List.map_take,List.mem_append] at present
          exact Or.inl (present.elim List.mem_of_mem_tail List.mem_of_mem_take)
        · simp only [inboxDeliveryLabels,inboxOccurrences,event,ite_eq_left owner,ite_eq_right rotated,
            List.map_tail] at present
          exact Or.inl (List.mem_of_mem_tail present)
      · exact Or.inl (by simpa only [inboxDeliveryLabels,inboxOccurrences,event,ite_eq_right owner] using present)

omit [DecidableEq Port] in
/-- Once a historical delivery label has left the inbox, later
deliveries cannot recreate it. -/
theorem inbox_delivery_label_absence_persists
    (G : Links Node Port) {r : Path (Config Node Port) (Action Node Port)} {i d a b}
    (born : d < a) (time : a ≤ b) (absent : d ∉ inboxDeliveryLabels G r i a) :
    d ∉ inboxDeliveryLabels G r i b := by
  induction time with
  | refl => exact absent
  | @step k earlier ih =>
    intro present
    rcases labels_subset_or_new G present with old | new
    · exact ih old
    · exact (Nat.ne_of_lt (born.trans_le earlier)) new

omit [DecidableEq Port] in
private theorem rotate_nodup {xs : List Nat} (unique : xs.Nodup) :
    (xs.tail ++ xs.take 1).Nodup := by
  cases xs with
  | nil => simp
  | cons hd tail =>
    obtain ⟨absent,rest⟩ := List.nodup_cons.mp unique
    have rotated : (tail ++ [hd]).Perm (hd :: tail) := by
      simpa only [List.singleton_append] using (List.perm_append_comm (l₁ := tail) (l₂ := [hd]))
    exact rotated.nodup_iff.mpr unique

omit [DecidableEq Port] in
/-- Within a process no two positions can carry the same physical
delivery event's label, even after arbitrary rotations. -/
theorem inbox_delivery_labels_nodup
    (G : Links Node Port) (r : Path (Config Node Port) (Action Node Port)) (i : Node) (n : Nat) :
    (inboxDeliveryLabels G r i n).Nodup := by
  induction n with
  | zero => simp [inboxDeliveryLabels,inboxOccurrences]
  | succ n ih =>
    cases event : r.events.get? n with
    | none => simpa only [inboxDeliveryLabels,inboxOccurrences,event] using ih
    | some hit =>
      obtain ⟨a,t⟩ := hit
      cases a with
      | respond _ x => exact x.elim
      | invoke j x =>
        cases x
        simpa only [inboxDeliveryLabels,inboxOccurrences,event] using ih
      | stop j | send j _ =>
        simpa only [inboxDeliveryLabels,inboxOccurrences,event] using ih
      | receive e msg =>
        by_cases target : G.target e = i
        · simp only [inboxDeliveryLabels,inboxOccurrences,event,ite_eq_left target,
            List.map_append,List.map_cons,List.map_nil]
          have fresh : n ∉ inboxDeliveryLabels G r i n := fun cyc =>
            (Nat.lt_irrefl _) (inbox_delivery_label_precedes_observation G cyc)
          have rot : (inboxDeliveryLabels G r i n ++ [n]).Perm (n :: inboxDeliveryLabels G r i n) := by
            simpa only [List.singleton_append] using
              (List.perm_append_comm (l₁ := inboxDeliveryLabels G r i n) (l₂ := [n]))
          exact rot.nodup_iff.mpr (List.nodup_cons.mpr ⟨fresh,ih⟩)
        · simpa only [inboxDeliveryLabels,inboxOccurrences,event,ite_eq_right target] using ih
      | internal j x =>
        cases x
        by_cases owner : j = i
        · by_cases rotated : (t (.inl i)).inbox.length = (inboxOccurrences G r i n).length
          · simpa only [inboxDeliveryLabels,inboxOccurrences,event,ite_eq_left owner,ite_eq_left rotated,
              List.map_append,List.map_tail,List.map_take] using rotate_nodup ih
          · simpa only [inboxDeliveryLabels,inboxOccurrences,event,ite_eq_left owner,ite_eq_right rotated,
              List.map_tail] using ih.tail
        · simpa only [inboxDeliveryLabels,inboxOccurrences,event,ite_eq_right owner] using ih

omit [DecidableEq Port] in
/-- Consuming, rather than deferring, an inbox head permanently
removes the physical delivery label of that occurrence. -/
theorem consumed_head_label_cannot_recur
    {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}
    {n k i p msg t d labels}
    (event : r.events.get? n = some (.internal i (),t))
    (head : inboxOccurrences G r i n = (d,p,msg) :: labels)
    (popped : (t (.inl i)).inbox = labels.map Prod.snd)
    (later : n < k) :
    d ∉ inboxDeliveryLabels G r i k := by
  have before : d < n := (inbox_occurrence_label_is_delivery G (head ▸ List.mem_cons_self ..)).1
  have unique := inbox_delivery_labels_nodup G r i n
  have absent : d ∉ labels.map Prod.fst := by
    have shaped : inboxDeliveryLabels G r i n = d :: labels.map Prod.fst := by
      simp [inboxDeliveryLabels,head]
    rw [shaped] at unique
    exact (List.nodup_cons.mp unique).1
  have shorter : (labels.map Prod.snd).length ≠ ((d,p,msg) :: labels).length := by simp
  have pendingGone : d ∉ inboxDeliveryLabels G r i (n+1) := by
    simpa only [inboxDeliveryLabels,inboxOccurrences,event,ite_eq_left rfl,ite_true,
      head,popped,ite_eq_right shorter,List.tail_cons] using absent
  exact inbox_delivery_label_absence_persists G (before.trans (Nat.lt_succ_self n)) later pendingGone

/-- A nonparent Report removes its exact labeled occurrence; any later
service of a Report, even one with equal payload, must use a different label. -/
theorem nonparent_report_debit_label_cannot_recur
    {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {n k i p v t d labels}
    (event : r.events.get? n = some (.internal i (),t))
    (head : inboxOccurrences G r i n = (d,p,.report v) :: labels)
    (nonparent : (r.stateAt n (.inl i)).parent ≠ some p)
    (later : n < k) :
    d ∉ inboxDeliveryLabels G r i k := by
  have projected := inbox_occurrences_erase G run i n
  rw [head,List.map_cons] at projected
  have popped : (t (.inl i)).inbox = labels.map Prod.snd := by
    rw [service_head_effect run.2 event projected.symm]
    simp [dispatch,receiveReport,nonparent]
  exact consumed_head_label_cannot_recur event head popped later

/-- Initiate installations consume their exact entries, including
when another entry carries identical metadata. -/
theorem installed_initiate_label_cannot_recur
    {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {n k i p l f mode t d labels}
    (event : r.events.get? n = some (.internal i (),t))
    (head : inboxOccurrences G r i n = (d,p,.initiate l f mode) :: labels)
    (later : n < k) :
    d ∉ inboxDeliveryLabels G r i k := by
  have projected := inbox_occurrences_erase G run i n
  rw [head,List.map_cons] at projected
  have popped : (t (.inl i)).inbox = labels.map Prod.snd := by
    rw [service_head_effect run.2 event projected.symm]
    unfold dispatch receiveInitiate
    dsimp only
    split
    · rw [probe_inbox]
    · rfl
  exact consumed_head_label_cannot_recur event head popped later

/-- A nonparent service with an actual positional Report head and the
ordinal-matched physical send of that copy. -/
structure ReportDebitOccurrence (G : Links Node Port)
    (r : Path (Config Node Port) (Action Node Port)) (i : Node) (n : Nat) where
  port : Port
  value : Option Nat
  deliveredAt : Nat
  sentAt : Nat
  sentState : Config Node Port
  deliveredState : Config Node Port
  serviceState : Config Node Port
  labels : List (Nat × (Port × Packet))
  sendBeforeDelivery : sentAt < deliveredAt
  deliveryBeforeService : deliveredAt < n
  head : inboxOccurrences G r i n = (deliveredAt,port,.report value) :: labels
  sendEvent : r.events.get? sentAt = some (.send (G.reverse port) (.report value),sentState)
  deliveryEvent : r.events.get? deliveredAt =
    some (.receive (G.reverse port) (.report value),deliveredState)
  serviceEvent : r.events.get? n = some (.internal i (),serviceState)
  nonparent : (r.stateAt n (.inl i)).parent ≠ some port
  matchOrdinal : WireOccurrenceMatch r (G.reverse port) sentAt deliveredAt

/-- Each actual debit has a positional, ordinal-matched Report witness. -/
theorem nonparent_report_has_debit_occurrence
    {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {n i p w t tail}
    (event : r.events.get? n = some (.internal i (),t))
    (head : (r.stateAt n (.inl i)).inbox = (p,.report w) :: tail)
    (nonparent : (r.stateAt n (.inl i)).parent ≠ some p) :
    Nonempty (ReportDebitOccurrence G r i n) := by
  obtain ⟨d,delivered,labels,u,atHead,receive⟩ := inbox_head_occurrence_has_delivery G run head
  obtain ⟨a,earlier,v,send,ordinal⟩ := receive_has_wire_occurrence run receive
  exact ⟨⟨p,w,d,a,v,u,t,labels,earlier,delivered,atHead,send,receive,event,nonparent,ordinal⟩⟩

/-- Two different nonparent Report services at a process correspond
to different physical Report sends, even if the payloads are equal.
This identifies Report transmissions, not the search obligations
that motivated those transmissions. -/
theorem ReportDebitOccurrence.distinct_send
    {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {i n k} (earlier : n < k)
    (first : ReportDebitOccurrence G r i n) (later : ReportDebitOccurrence G r i k) :
    first.sentAt ≠ later.sentAt := by
  have fresh := nonparent_report_debit_label_cannot_recur run first.serviceEvent
    first.head first.nonparent earlier
  have laterLabel : later.deliveredAt ∈ inboxDeliveryLabels G r i k := by
    simp [inboxDeliveryLabels,later.head]
  have different : first.deliveredAt ≠ later.deliveredAt := fun same =>
    fresh (same.symm ▸ laterLabel)
  intro sameSend
  have event := first.sendEvent.symm.trans (sameSend ▸ later.sendEvent)
  have actionEq := congrArg Prod.fst (Option.some.inj event)
  have portEq := (PointToPoint.Action.send.inj actionEq).1
  have ordinal := later.matchOrdinal
  have delivery := later.deliveryEvent
  rw [← portEq] at ordinal delivery
  rcases lt_trichotomy first.deliveredAt later.deliveredAt with less | equal | greater
  · exact wire_occurrence_send_ne_of_receive_lt less first.deliveryEvent first.matchOrdinal ordinal sameSend
  · exact different equal
  · exact wire_occurrence_send_ne_of_receive_lt greater delivery ordinal first.matchOrdinal sameSend.symm


/-- The physical send associated with one debit does not depend on
the witness used to expose the positional and wire traces. -/
theorem ReportDebitOccurrence.same_service_same_send
    {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)} {i n}
    (first second : ReportDebitOccurrence G r i n) :
    first.sentAt = second.sentAt := by
  have equal := (List.cons.inj (first.head.symm.trans second.head)).1
  obtain ⟨delivery,pair⟩ := Prod.mk.inj equal
  have port := (Prod.mk.inj pair).1
  have send := second.sendEvent
  have ordinal := second.matchOrdinal
  rw [← port] at send
  rw [← port,← delivery] at ordinal
  exact wire_occurrence_send_unique first.sendEvent send first.matchOrdinal ordinal


end DistributedAlgorithms.GHS.Protocol

