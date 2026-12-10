import DistributedAlgorithms.IOA.AsyncLCRHistory

/-! Deadline analysis of asynchronous LCR by clockwise distance, rather than
by the number of messages waiting in any queue. -/
namespace DistributedAlgorithms.AsyncLCR

open IOA
open DistributedAlgorithms.Ring
open scoped NNReal

variable {n : Nat} [NeZero n] {uid : Fin n → Nat}
variable {r : Path (Config n) (Act n)} {time : Nat → ℝ≥0}

def SendBy (uid : Fin n → Nat) (r : Path (Config n) (Act n))
    (time : Nat → ℝ≥0) (l d : Duration) (h : Nat) : Prop :=
  ∀ k e v t, r.events.get? k = some (.send e v,t) →
    tagOffset uid v e = h → time (k+1) ≤ h • (l.val+d.val) + l.val

def ReceiveBy (uid : Fin n → Nat) (r : Path (Config n) (Act n))
    (time : Nat → ℝ≥0) (l d : Duration) (h : Nat) : Prop :=
  ∀ k e v t, r.events.get? k = some (.receive e v,t) →
    tagOffset uid v e = h → time (k+1) ≤ (h+1) • (l.val+d.val)

omit [NeZero n] in
private theorem sent_label {a : Act n} {e : Fin n} {v : Nat}
    (decoded : sentOn e a = some v) : a = .send e v := by
  cases a <;> simp_all [sentOn]

omit [NeZero n] in
private theorem received_label {a : Act n} {e : Fin n} {v : Nat}
    (decoded : receivedOn e a = some v) : a = .receive e v := by
  cases a <;> simp_all [receivedOn]

private theorem forward_label {a : Act n} {i : Fin n} {v : Nat}
    (decoded : forwardedTo uid i a = some v) :
    ∃ e, a = .receive e v ∧ advance e 1 = i ∧ uid i < v := by
  cases a <;> simp [forwardedTo] at decoded
  next e w =>
    rcases decoded with ⟨⟨dest,greater⟩,rfl⟩
    exact ⟨e,rfl,dest,greater⟩

private theorem send_rank_entry (run : r.IsExecution (network uid)) (live : NoStops r)
    {k : Nat} {e : Fin n} {v : Nat} {t : Config n}
    (hit : r.events.get? k = some (.send e v,t)) :
    (uid e :: payloadHistory r (forwardedTo uid e) k)[(payloadHistory r (sentOn e) k).length]? = some v := by
  apply head_ordinal
  rw [← (send_node (run.2 _ _ _ hit)).2.1]
  exact outgoing_history_balance run live e k

private theorem receive_rank_entry (run : r.IsExecution (network uid))
    {k : Nat} {e : Fin n} {v : Nat} {t : Config n}
    (hit : r.events.get? k = some (.receive e v,t)) :
    (payloadHistory r (sentOn e) k)[(payloadHistory r (receivedOn e) k).length]? = some v := by
  apply head_ordinal
  rw [← receive_queue (run.2 _ _ _ hit)]
  exact link_history_balance run e k

private theorem send_entry_time (distinct : Function.Injective uid)
    (run : r.IsExecution (network uid)) (live : NoStops r) (originTime : time 0 = 0)
    {l d : Duration} {h : Nat}
    (receives : ∀ j < h, ReceiveBy uid r time l d j)
    {k : Nat} {e : Fin n} {v : Nat} {t : Config n}
    (hit : r.events.get? k = some (.send e v,t)) (offset : tagOffset uid v e = h) :
    ∃ earlier ≤ k, time earlier ≤ h • (l.val+d.val) ∧
      (uid e :: payloadHistory r (forwardedTo uid e) earlier)[(payloadHistory r (sentOn e) k).length]? = some v := by
  have entry := send_rank_entry run live hit
  cases rank : (payloadHistory r (sentOn e) k).length with
  | zero =>
    rw [rank] at entry
    have same : uid e = v := Option.some.inj entry
    exact ⟨0, Nat.zero_le _, by rw [originTime]; exact zero_le, Option.some.inj entry ▸ rfl⟩
  | succ ordinal =>
    have atRank : (payloadHistory r (forwardedTo uid e) k)[ordinal]? = some v := by
      simpa [rank] using entry
    obtain ⟨j, before, label, state, event, sel, priorRank⟩ := payload_origin k atRank
    obtain ⟨prevEdge, rfl, successor, greater⟩ := forward_label sel
    have tag := receive_tag distinct run event
    have next := offset_after_forward distinct tag (successor.symm ▸ greater)
    rw [successor, offset] at next
    have due := receives (tagOffset uid v prevEdge) (by omega) j prevEdge v state event rfl
    refine ⟨j+1, before, ?_, ?_⟩
    · rwa [next]
    · simpa [rank, priorRank] using (appended_at_rank event sel)

private theorem prev_send_time (distinct : Function.Injective uid)
    (run : r.IsExecution (network uid)) (live : NoStops r) {top : Fin n}
    (maximal : LCR.IsMaximum uid top) {l d : Duration} {h : Nat}
    (sends : ∀ j < h, SendBy uid r time l d j)
    {k : Nat} {e : Fin n} {v : Nat} {t : Config n}
    (hit : r.events.get? k = some (.send e v,t)) (offset : tagOffset uid v e = h)
    {j : Nat} (before : j < k) (previous : SelectedEvent r (sentOn e) j) :
    time (j+1) ≤ h • (l.val+d.val) := by
  obtain ⟨label,s,w,event,selected⟩ := previous
  have same := sent_label selected
  subst label
  have smaller := strict_event_offsets before event selected hit
    (show sentOn e (.send e v) = some v by simp [sentOn])
    (sends_ordered distinct run live maximal (k+1) e)
  rw [offset] at smaller
  have sent := sends _ smaller j e w s event rfl
  calc
    time (j+1) ≤ tagOffset uid w e • (l.val+d.val) + l.val := sent
    _ ≤ tagOffset uid w e • (l.val+d.val) + (l.val+d.val) :=
      add_le_add le_rfl (le_add_right le_rfl)
    _ = (tagOffset uid w e + 1) • (l.val+d.val) := by rw [succ_nsmul]
    _ ≤ h • (l.val+d.val) := nsmul_le_nsmul_left (zero_le) (by omega)

private theorem prev_receive_time (distinct : Function.Injective uid)
    (run : r.IsExecution (network uid)) (live : NoStops r) {top : Fin n}
    (maximal : LCR.IsMaximum uid top) {l d : Duration} {h : Nat}
    (receives : ∀ j < h, ReceiveBy uid r time l d j)
    {k : Nat} {e : Fin n} {v : Nat} {t : Config n}
    (hit : r.events.get? k = some (.receive e v,t)) (offset : tagOffset uid v e = h)
    {j : Nat} (before : j < k) (previous : SelectedEvent r (receivedOn e) j) :
    time (j+1) ≤ h • (l.val+d.val) := by
  obtain ⟨label,s,w,event,selected⟩ := previous
  have same := received_label selected
  subst label
  have smaller := strict_event_offsets before event selected hit
    (show receivedOn e (.receive e v) = some v by simp [receivedOn])
    (receives_ordered distinct run live maximal (k+1) e)
  rw [offset] at smaller
  exact (receives _ smaller j e w s event rfl).trans
    (nsmul_le_nsmul_left (zero_le) (by omega))

omit [NeZero n] in
private theorem no_send_selected {e : Fin n} {j : Nat} (quiet : ¬ SelectedEvent r (sentOn e) j) :
    ¬ SendAt r e j := by
  rintro ⟨v,t,hit⟩
  exact quiet ⟨.send e v,t,v,hit,by simp [sentOn]⟩

omit [NeZero n] in
private theorem no_receive_selected {e : Fin n} {j : Nat} (quiet : ¬ SelectedEvent r (receivedOn e) j) :
    ¬ ReceiveAt r e j := by
  rintro ⟨v,t,hit⟩
  exact quiet ⟨.receive e v,t,v,hit,by simp [receivedOn]⟩

private theorem at_max_boundary {a b : Nat} {limit : ℝ≥0}
    (one : time a ≤ limit) (two : time b ≤ limit) : time (max a b) ≤ limit := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

/-- Actual send and delivery times, indexed by the distance of their payload
from its origin. This exposes the overlap of queued work on successive hops. -/
theorem event_deadlines (distinct : Function.Injective uid)
    (run : r.IsExecution (network uid)) (live : NoStops r) {top : Fin n}
    (maximal : LCR.IsMaximum uid top) {bound : (tasks uid).Task → Option Duration}
    (clock : r.Admissible (tasks uid) bound time) {l d : Duration}
    (sendBound : ∀ i, bound (sendTask uid i) = some l)
    (receiveBound : ∀ i, bound (arrivalTask uid i) = some d) (h : Nat) :
    SendBy uid r time l d h ∧ ReceiveBy uid r time l d h := by
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    have sends : SendBy uid r time l d h := by
      intro k e v t hit offset
      obtain ⟨a, le, previous, quiet⟩ := after_last_selected r (sentOn e) k
      obtain ⟨b, entered, inserted, entry⟩ :=
        send_entry_time distinct run live clock.origin (fun j hj => (ih j hj).2) hit offset
      have aTime : time a ≤ h • (l.val+d.val) := by
        rcases previous with rfl | ⟨j,rfl,selected⟩
        · rw [clock.origin]
          exact zero_le
        · exact prev_send_time distinct run live maximal (fun u hu => (ih u hu).1)
            hit offset (show j < k from le) selected
      have pref (x y : Nat) (along : x ≤ y) :
          uid e :: payloadHistory r (forwardedTo uid e) x <+:
            uid e :: payloadHistory r (forwardedTo uid e) y := by
        obtain ⟨extra, same⟩ := payloadHistory_prefix r (forwardedTo uid e) along
        exact ⟨extra, by rw [← same]; rfl⟩
      have ready := ready_after_entry (outgoing_history_balance run live e)
        pref le entered quiet entry
      obtain ⟨j, begins, sent, due, first⟩ :=
        first_send_deadline run live clock (sendBound e) ready
      have exactTime : j = k := by
        by_cases earlier : j < k
        · exact (no_send_selected (quiet j (le_trans (Nat.le_max_left ..) begins) earlier) sent).elim
        by_cases later : k < j
        · exact (first k (max_le le entered) later ⟨v,t,hit⟩).elim
        omega
      subst j
      exact due.trans (add_le_add (at_max_boundary aTime inserted) le_rfl)
    refine ⟨sends, ?_⟩
    intro k e v t hit offset
    obtain ⟨a, le, previous, quiet⟩ := after_last_selected r (receivedOn e) k
    obtain ⟨j, before, label, s, sendEvent, select, ordinal⟩ :=
      payload_origin k (receive_rank_entry run hit)
    have same := sent_label select
    subst label
    have inserted := sends j e v s sendEvent offset
    have entry :
        (payloadHistory r (sentOn e) (j+1))[(payloadHistory r (receivedOn e) k).length]? = some v := by
      rw [← ordinal]
      exact appended_at_rank sendEvent select
    have aTime : time a ≤ h • (l.val+d.val)+l.val := by
      rcases previous with rfl | ⟨b,rfl,selected⟩
      · rw [clock.origin]
        exact zero_le
      · exact (prev_receive_time distinct run live maximal (fun i hi => (ih i hi).2)
          hit offset (show b < k from le) selected).trans (le_add_right le_rfl)
    have ready := ready_after_entry (link_history_balance run e)
      (fun x y h => payloadHistory_prefix r (sentOn e) h) le before quiet entry
    obtain ⟨b, begins, arrived, due, first⟩ :=
      first_receive_deadline run clock (receiveBound e) ready
    have exactTime : b = k := by
      by_cases earlier : b < k
      · exact (no_receive_selected (quiet b (le_trans (Nat.le_max_left ..) begins) earlier) arrived).elim
      by_cases later : k < b
      · exact (first k (max_le le before) later ⟨v,t,hit⟩).elim
      omega
    subst b
    calc
      time (k+1) ≤ time (max a (j+1)) + d.val := due
      _ ≤ (h • (l.val+d.val)+l.val) + d.val :=
        add_le_add (at_max_boundary aTime inserted) le_rfl
      _ = (h+1) • (l.val+d.val) := by rw [succ_nsmul, add_assoc]

private theorem reported_has_announcement (run : r.IsExecution (network uid))
    (i : Fin n) (k : Nat) (reported : (node (r.stateAt k) i).status = .reported) :
    ∃ j < k, AnnounceAt r i j := by
  induction k with
  | zero =>
    have start : node r.start i = ⟨[uid i], .searching⟩ := run.1 (.inl i)
    simp [Path.stateAt, start] at reported
  | succ k ih =>
    cases h : r.events.get? k with
    | none =>
      rw [show r.stateAt (k+1) = r.stateAt k by simp [Path.stateAt,h]] at reported
      obtain ⟨j, earlier, announces⟩ := ih reported
      exact ⟨j, Nat.lt_succ_of_lt earlier, announces⟩
    | some pair =>
      rcases pair with ⟨a,t⟩
      rw [Path.poststate h] at reported
      rcases status_step i (run.2 _ _ _ h) with same | ⟨_, status⟩ | ⟨rfl, _, _⟩ | ⟨_, status⟩
      · obtain ⟨j, earlier, announces⟩ := ih (same.symm.trans reported)
        exact ⟨j, Nat.lt_succ_of_lt earlier, announces⟩
      · rw [status] at reported
        cases reported
      · exact ⟨k, Nat.lt_succ_self _, t, h⟩
      · rw [status] at reported
        cases reported

/-- In the failure-free clock model the maximum makes its announcement by
n times the combined send and delivery deadline, plus one local deadline. -/
theorem maximum_announces_by (distinct : Function.Injective uid)
    (run : r.IsFairExecution (tasks uid)) (live : NoStops r) {top : Fin n}
    (maximal : LCR.IsMaximum uid top) {bound : (tasks uid).Task → Option Duration}
    (clock : r.Admissible (tasks uid) bound time) {l d : Duration}
    (sendBound : ∀ i, bound (sendTask uid i) = some l)
    (receiveBound : ∀ i, bound (arrivalTask uid i) = some d)
    (announceBound : bound (announceTask uid top) = some l) :
    ∃ j, AnnounceAt r top j ∧ time (j+1) ≤ n • (l.val+d.val) + l.val := by
  have pos := Nat.pos_of_ne_zero (NeZero.ne n)
  let e := advance top (n-1)
  obtain ⟨a,waiting⟩ := relay_maximum distinct run live maximal (n-1) (by omega)
  obtain ⟨p, _, s, send⟩ := member_eventually_sent run live waiting
  obtain ⟨k, _, t, delivered, _⟩ := PointToPoint.network_send_eventually_received
    (endpoints uid) (processTasks uid) r e run send
  have rank : tagOffset uid (uid top) e = n-1 := by
    apply tagOffset_eq distinct (origin := top) (by omega) rfl rfl
    intro j positive proper
    exact lt_of_le_of_ne (maximal _)
      (fun same => before_lap_ne top positive (by omega) (distinct same))
  have arrival := (event_deadlines distinct run.1 live maximal clock sendBound receiveBound
    (n-1)).2 k e (uid top) t delivered rank
  rw [show n-1+1=n by omega] at arrival
  have here : advance e 1 = top := by
    change advance (advance top (n-1)) 1 = top
    rw [advance_add, show n-1+1=n by omega, advance_lap]
  have update := receive_node (run.1.2 _ _ _ delivered)
  rw [here] at update
  have selected : (node (r.stateAt (k+1)) top).status = .chosen ∨
      (node (r.stateAt (k+1)) top).status = .reported := by
    have active := never_stopped run.1 live top k
    rw [Path.poststate delivered, update]
    cases old : (node (r.stateAt k) top).status <;> simp_all [incoming]
  rcases selected with chosen | reported
  · obtain ⟨j, _, announced, byTime⟩ :=
      chosen_announce_deadline run.1 live clock announceBound chosen
    exact ⟨j,announced,byTime.trans (add_le_add arrival le_rfl)⟩
  · obtain ⟨j, earlier, announced⟩ := reported_has_announcement run.1 top (k+1) reported
    exact ⟨j,announced,(clock.mono (show j+1 ≤ k+1 from earlier)).trans
      (arrival.trans (le_add_right le_rfl))⟩

end DistributedAlgorithms.AsyncLCR
