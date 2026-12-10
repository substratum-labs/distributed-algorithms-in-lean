import DistributedAlgorithms.IOA.AsyncGHSMarkedConnectOrder
import DistributedAlgorithms.IOA.AsyncGHSCoreSeedOrder

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- A port on which a node strictly absorbs a Connect can have sent its
own Connect only before the absorption handler. -/
theorem connect_send_precedes_strict_absorption_on_port
    (run : r.IsExecution (network G)) {a k p l tag v t tail}
    (sent : r.events.get? a = some (.send p (.connect l),v))
    (service : r.events.get? k = some (.internal (G.source p) (),t))
    (head : (r.stateAt k (.inl (G.source p))).inbox = (p,.connect tag) :: tail)
    (strict : tag < (r.stateAt k (.inl (G.source p))).level) : a < k := by
  let i := G.source p
  have awake : (r.stateAt k (.inl i)).phase ≠ .asleep := by
    intro asleep
    have zero := coreless_level_invariant.stateAt run k i
      (sleeping_core_invariant.stateAt run k i asleep)
    exact (Nat.not_lt_zero tag) (zero ▸ strict)
  have part : Participates (process G i) (r.stateAt k (.inl i)) (.internal i ()) (t (.inl i)) :=
    (run.2 k _ t service).2 (.inl i)
  have move : localStep G i (r.stateAt k (.inl i)) (.internal i ()) (t (.inl i)) := by
    simpa [Participates,process,PointToPoint.role,PointToPoint.control,i] using part
  have empty := move.2.2.2.2.1
  let s : State Port := {r.stateAt k (.inl i) with inbox := tail}
  have wakeEq : wake (G.incident i) G.weight s = s := by
    unfold wake
    exact ite_eq_right (show s.phase ≠ .asleep from awake)
  have effect := service_head_effect run.2 service head
  change t (.inl i) = receiveConnect (G.incident i) G.weight s p tag at effect
  unfold receiveConnect at effect
  dsimp only at effect
  rw [wakeEq,ite_eq_left (show tag < s.level from strict)] at effect
  have afterBranch : HasBranch (r.stateAt (k+1)) i p := by
    change (r.stateAt (k+1) (.inl i)).status p = .branch
    rw [show r.stateAt (k+1) = t by simp only [Path.stateAt,service],effect]
    cases core : s.core <;> by_cases searching : s.phase = .searching <;>
      simp [core,searching,select,emit]
  have afterAbsent : (p,.connect l) ∉ (t (.inl i)).outbox := by
    rw [effect]
    have sEmpty : s.outbox = [] := empty
    cases core : s.core <;> by_cases searching : s.phase = .searching <;>
      simp [core,searching,select,emit,sEmpty]
  obtain ⟨j,ja,eventKind,staged,event,absent,window⟩ := sent_connect_has_staging_snapshot run sent
  rcases lt_trichotomy j k with earlier | same | later
  · by_contra! ka
    exact List.not_mem_nil (empty ▸ (window k earlier ka).1)
  · subst j
    have queued := (window (k+1) (Nat.lt_succ_self k) ja).1
    rw [show r.stateAt (k+1) = t by simp only [Path.stateAt,service]] at queued
    exact (afterAbsent queued).elim
  · have marked := branch_persists run.2 later afterBranch
    have queued := (window (j+1) (Nat.lt_succ_self j) ja).1
    rw [show r.stateAt (j+1) = staged by simp only [Path.stateAt,event]] at queued
    exact (connect_generation_requires_unselected run event absent queued marked).elim

/-- An exact delivery sent on a strictly absorbing port after the
absorption cannot reach the peer's head while its reciprocal Connect
still awaits the successor-announcement handler. -/
theorem reciprocal_announcement_precedes_post_absorption_delivery_head
    (run : r.IsExecution (network G)) {k j p tag tail t next b d h packet v labels}
    (service : r.events.get? k = some (.internal (G.source p) (),t))
    (head : (r.stateAt k (.inl (G.source p))).inbox = (p,.connect tag) :: tail)
    (strict : tag < (r.stateAt k (.inl (G.source p))).level)
    (announcement : CoreAnnouncementAt G r (G.reverse p) j next)
    (after : k < b) (before : b < d) (later : d < h)
    (received : r.events.get? d = some (.receive p packet,v))
    (matched : WireOccurrenceMatch r p b d)
    (newHead : inboxDeliveryLabels G r (G.target p) h = d :: labels) :
    j < h := by
  obtain ⟨_,c,ck,_,_,_,mark⟩ := inbox_connect_has_level_witness run (head ▸ List.mem_cons_self ..)
  have atDelivery := branch_persists run.2 (ck.trans (after.trans before)).le mark
  have nonbasic : (r.stateAt d (.inl (G.target p))).status (G.reverse p) ≠ .basic := by
    change (r.stateAt d (.inl (G.target p))).status (G.reverse p) = .branch at atDelivery
    simp [atDelivery]
  obtain ⟨remote,rest,w,event,front,marked,_,_⟩ := announcement
  obtain ⟨_,a,_,x,oldSend,_,_⟩ :=
    inbox_connect_has_level_witness run (front ▸ List.mem_cons_self ..)
  rw [G.reverse_reverse] at oldSend
  have ak := connect_send_precedes_strict_absorption_on_port run oldSend service head strict
  obtain ⟨c',_,cd,y,oldReceive⟩ :=
    wire_occurrence_earlier_sends_delivered run before matched (ak.trans after) oldSend
  obtain ⟨z,zh,done⟩ :=
    marked_connect_completes_before_later_delivery_head run oldReceive received
      rfl rfl cd later nonbasic newHead
  have intended : ConnectCompletedAt G r (G.target p) (G.reverse p) remote j := by
    have raw : ConnectCompletedAt G r (G.source (G.reverse p)) (G.reverse p) remote j :=
      ⟨w,rest,event,front,Or.inr marked⟩
    simpa only [G.source_reverse] using raw
  obtain ⟨w',rest',event',front',complete'⟩ := intended
  obtain ⟨y',tail',service',head',complete⟩ := done
  have equal :=
    completed_connect_index_unique run event' front' complete' service' head' complete
  exact equal ▸ zh


end DistributedAlgorithms.GHS.Protocol

