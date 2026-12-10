import DistributedAlgorithms.IOA.AsyncGHSConnectCompletion
import DistributedAlgorithms.IOA.AsyncGHSCoreOrigin
import DistributedAlgorithms.IOA.AsyncGHSCorelessTraffic
import DistributedAlgorithms.IOA.AsyncGHSTestSnapshot

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- The exact nondeferring local Connect event that announces a successor
level and names the weight of this port. -/
def CoreAnnouncementAt (G : Links Node Port) (r : Path (Config Node Port) (Action Node Port))
    (p : Port) (j level : Nat) : Prop :=
  let i := G.source p
  ∃ k tail after, r.events.get? j = some (.internal i (),after) ∧
    (r.stateAt j (.inl i)).inbox = (p,.connect k) :: tail ∧
    let woken := wake (G.incident i) G.weight {r.stateAt j (.inl i) with inbox := tail}
    woken.status p ≠ .basic ∧ woken.level ≤ k ∧ level = woken.level + 1

omit [DecidableEq Node] in
theorem CoreSeedBefore.has_announcement {n level core : Nat}
    (seed : CoreSeedBefore G r n level core) :
    ∃ p j, j < n ∧ core = G.weight p ∧ CoreAnnouncementAt G r p j level := by
  obtain ⟨j,before,i,p,k,tail,after,event,head,owner,marked,ready,rank,name⟩ := seed
  subst i
  exact ⟨p,j,before,name,k,tail,after,event,head,marked,ready,rank⟩

/-- An oriented port can give only one successor announcement, with a
uniquely determined level, even across distinct candidate witnesses. -/
theorem CoreAnnouncementAt.unique (run : r.IsExecution (network G)) {p j j' level level'}
    (first : CoreAnnouncementAt G r p j level)
    (second : CoreAnnouncementAt G r p j' level') : j = j' ∧ level = level' := by
  obtain ⟨k,tail,u,event,head,marked,_,rank⟩ := first
  obtain ⟨k',tail',u',event',head',marked',_,rank'⟩ := second
  have sameIndex := completed_connect_index_unique run event head (Or.inr marked)
    event' head' (Or.inr marked')
  subst j'
  have sameTail := (List.cons.inj (head.symm.trans head')).2
  subst tail'
  exact ⟨rfl,rank.trans rank'.symm⟩

private theorem announcement_state_matches_wake {ports : List Port} {weight : Port → Nat}
    {s : State Port} {p : Port} {k : Nat}
    (marked : (wake ports weight s).status p ≠ .basic)
    (ready : (wake ports weight s).level ≤ k) :
    (receiveConnect ports weight s p k).level = (wake ports weight s).level ∧
    (receiveConnect ports weight s p k).status p = (wake ports weight s).status p ∧
    (receiveConnect ports weight s p k).core = s.core := by
  have core : (wake ports weight s).core = s.core := by
    unfold wake
    split
    · split <;> rfl
    · rfl
  unfold receiveConnect
  dsimp only
  rw [ite_eq_right (Nat.not_lt_of_ge ready),ite_eq_right marked]
  exact ⟨rfl,rfl,core⟩

private theorem CoreAnnouncementAt.poststate_and_input (run : r.IsExecution (network G))
    {p j level} (announcement : CoreAnnouncementAt G r p j level) :
    ∃ u k d v, d < j ∧ r.events.get? j = some (.internal (G.source p) (),u) ∧
      r.events.get? d = some (.send (G.reverse p) (.connect k),v) ∧
      (r.stateAt d (.inl (G.target p))).level = k ∧
      (u (.inl (G.source p))).level ≤ k ∧ level = (u (.inl (G.source p))).level + 1 ∧
      (u (.inl (G.source p))).status p ≠ .basic ∧
      (u (.inl (G.source p))).core = (r.stateAt j (.inl (G.source p))).core := by
  obtain ⟨k,tail,u,event,head,marked,ready,rank⟩ := announcement
  obtain ⟨_,d,before,v,sent,senderLevel,_⟩ :=
    inbox_connect_has_level_witness run (head ▸ List.mem_cons_self ..)
  have effect := service_head_effect run.2 event head
  change u (.inl (G.source p)) = receiveConnect (G.incident (G.source p)) G.weight
    {r.stateAt j (.inl (G.source p)) with inbox := tail} p k at effect
  refine ⟨u,k,d,v,before,event,sent,senderLevel,?_⟩
  rw [effect]
  obtain ⟨levelEq,statusEq,coreEq⟩ := announcement_state_matches_wake marked ready
  exact ⟨levelEq.trans_le ready,rank.trans (congrArg (· + 1) levelEq.symm),
    fun bad => marked (statusEq.symm.trans bad),coreEq⟩

/-- Unequal reciprocal announcements before any level drop require the
lower announcer to finish its service on a Rejected port and only later
send the Connect that triggered the higher announcement. -/
theorem unequal_reciprocal_announcements_require_late_rejected_connect
    (run : r.IsExecution (network G)) {bound p j j' low high}
    (first : CoreAnnouncementAt G r p j low) (second : CoreAnnouncementAt G r (G.reverse p) j' high)
    (firstBefore : j < bound)
    (noDrop : ∀ n < bound, ∀ i : Node,
      (r.stateAt n (.inl i)).level ≤ (r.stateAt (n+1) (.inl i)).level)
    (different : low < high) :
    ∃ d, j < d ∧ d < j' ∧ ∃ u v k,
      r.events.get? j = some (.internal (G.source p) (),u) ∧
      r.events.get? d = some (.send p (.connect k),v) ∧
      (u (.inl (G.source p))).status p = .rejected ∧
      (u (.inl (G.source p))).core ≠ none ∧ low ≤ k ∧ high ≤ k + 1 ∧
      ∃ gen, j < gen ∧ gen < d ∧ ∃ a staged,
        r.events.get? gen = some (a,staged) ∧
        (r.stateAt gen (.inl (G.source p))).status p = .rejected ∧
        (p,Packet.connect k) ∉ (r.stateAt gen (.inl (G.source p))).outbox ∧
        (p,Packet.connect k) ∈ (staged (.inl (G.source p))).outbox := by
  obtain ⟨u,_,_,_,_,event,_,_,_,lowRank,nonbasic,coreEq⟩ := first.poststate_and_input run
  obtain ⟨u',k,d,v,before,_,sent,advertised,guard,highRank,_,_⟩ :=
    second.poststate_and_input run
  have out : r.events.get? d = some (.send p (.connect k),v) := by
    simpa only [G.reverse_reverse] using sent
  have senderLevel : (r.stateAt d (.inl (G.source p))).level = k := by
    rw [← G.target_reverse p]
    exact advertised
  have raised : (u (.inl (G.source p))).level < k := by omega
  have post : r.stateAt (j+1) = u := by simp only [Path.stateAt,event]
  have orderedLevels {a b : Nat} (ordered : a ≤ b) : b ≤ bound → ∀ i : Node,
      (r.stateAt a (.inl i)).level ≤ (r.stateAt b (.inl i)).level := by
    induction ordered with
    | refl => exact fun _ _ => le_rfl
    | @step h _ ih =>
      intro limit i
      exact (ih (Nat.le_of_succ_le limit) i).trans
        (noDrop h (Nat.lt_of_succ_le limit) i)
  have late : j < d := by
    by_contra! early
    have impossible := orderedLevels (early.trans (Nat.le_succ j))
      (show j+1 ≤ bound from firstBefore) (G.source p)
    rw [senderLevel,post] at impossible
    omega
  obtain ⟨gen,genAfter,genBefore,a,staged,genEvent,genNonbranch,absent,queued⟩ :=
    later_higher_connect_has_later_staging run late event out raised
  have nonbranch : (u (.inl (G.source p))).status p ≠ .branch :=
    fun branch => genNonbranch (branch_persists run.2 genAfter (post.symm ▸ branch))
  have rejected : (u (.inl (G.source p))).status p = .rejected := by
    cases status : (u (.inl (G.source p))).status p
    · exact (nonbasic status).elim
    · exact (nonbranch status).elim
    · rfl
  have named : (u (.inl (G.source p))).core ≠ none := by
    intro empty
    exact coreless_port_not_rejected run (j+1) (G.source p)
      (post.symm ▸ empty) p (post.symm ▸ rejected)
  have genNonbasic := nonbasic_persists run.2 genAfter (post.symm ▸ nonbasic)
  have genRejected : (r.stateAt gen (.inl (G.source p))).status p = .rejected := by
    cases status : (r.stateAt gen (.inl (G.source p))).status p
    · exact (genNonbasic status).elim
    · exact (genNonbranch status).elim
    · rfl
  exact ⟨d,late,before,u,v,k,event,out,rejected,named,by omega,by omega,
    gen,genAfter,genBefore,a,staged,genEvent,genRejected,absent,queued⟩

/-- To get one level from both directions of an edge, it suffices to
exclude staging a Connect while its port is Rejected on the prefix. -/
theorem reciprocal_announcement_level_agrees_of_no_rejected_staging
    (run : r.IsExecution (network G)) {bound p j j' level level'}
    (first : CoreAnnouncementAt G r p j level)
    (second : CoreAnnouncementAt G r (G.reverse p) j' level')
    (firstBefore : j < bound) (secondBefore : j' < bound)
    (noDrop : ∀ n < bound, ∀ i : Node,
      (r.stateAt n (.inl i)).level ≤ (r.stateAt (n+1) (.inl i)).level)
    (noRejected : ∀ n < bound, ∀ q k a t,
      r.events.get? n = some (a,t) →
      (q,Packet.connect k) ∉ (r.stateAt n (.inl (G.source q))).outbox →
      (q,Packet.connect k) ∈ (t (.inl (G.source q))).outbox →
      (r.stateAt n (.inl (G.source q))).status q ≠ .rejected) :
    level = level' := by
  have impossible {q a b low high} (lower : CoreAnnouncementAt G r q a low)
      (higher : CoreAnnouncementAt G r (G.reverse q) b high)
      (lowerBefore : a < bound) (higherBefore : b < bound) (strict : low < high) : False := by
    obtain ⟨d,_,sendBefore,_,_,k,_,_,_,_,_,_,gen,_,stageBefore,action,t,staged,rejected,absent,queued⟩ :=
      unequal_reciprocal_announcements_require_late_rejected_connect run lower higher lowerBefore noDrop strict
    exact noRejected gen (stageBefore.trans (sendBefore.trans higherBefore)) q k action t
      staged absent queued rejected
  rcases lt_trichotomy level level' with less | same | greater
  · exact (impossible first second firstBefore secondBefore less).elim
  · exact same
  · have reversed : CoreAnnouncementAt G r (G.reverse (G.reverse p)) j level := by
      rw [G.reverse_reverse]
      exact first
    exact (impossible second reversed secondBefore firstBefore greater).elim


/-- A rejected staging must follow a saved best hop. Waking initializes
from Basic and cannot generate the rejected-port case. -/
theorem rejected_connect_staging_uses_best_hop (run : r.IsExecution (network G))
    {n i a t p l} (event : r.events.get? n = some (a,t))
    (absent : (p,Packet.connect l) ∉ (r.stateAt n (.inl i)).outbox)
    (staged : (p,Packet.connect l) ∈ (t (.inl i)).outbox)
    (rejected : (r.stateAt n (.inl i)).status p = .rejected) :
    (r.stateAt n (.inl i)).bestHop = some p := by
  have noWake (asleep : (r.stateAt n (.inl i)).phase = .asleep) : False := by
    have basic := (sleeping_quiet_at run n i asleep).2.2 p
    rw [rejected] at basic
    cases basic
  rcases actual_connect_generation run event absent staged with
    ⟨_,wake⟩ | ⟨q,packet,tail,_,head,cause⟩
  · exact (noWake wake.1).elim
  · cases cause with
    | wakingConnect wake | wakingTest wake => exact (noWake wake.1).elim
    | changeRoot follow | parentReport follow => exact follow.1

private theorem unsafe_best_has_earlier_trigger (run : r.IsExecution (network G)) (n : Nat)
    (i : Node) (counts : ∀ k < n, ProbeMessageInvariant G (r.stateAt k))
    (bestUnsafe : ¬ BestHopUnrejected (r.stateAt n (.inl i))) :
    ∃ j < n, ∃ t p packet tail, r.events.get? j = some (.internal i (),t) ∧
      (r.stateAt j (.inl i)).inbox = (p,packet) :: tail ∧
      RejectedBestCause (G.incident i) G.weight {r.stateAt j (.inl i) with inbox := tail} p packet := by
  induction n with
  | zero =>
    have init : r.start (.inl i) = initial := run.1 (.inl i)
    simp [BestHopUnrejected,Path.stateAt,init,initial] at bestUnsafe
  | succ n ih =>
    by_cases safe : BestHopUnrejected (r.stateAt n (.inl i))
    · cases event : r.events.get? n with
      | none => exact (bestUnsafe (by simpa only [Path.stateAt,event] using safe)).elim
      | some hit =>
        obtain ⟨a,t⟩ := hit
        have bad : ¬ BestHopUnrejected (t (.inl i)) := by
          simpa only [Path.stateAt,event] using bestUnsafe
        unfold BestHopUnrejected at bad
        push Not at bad
        obtain ⟨e,best,rejected⟩ := bad
        obtain ⟨p,packet,tail,rfl,head,cause⟩ := rejected_best_hop_has_trigger run event safe
          (best_basic_quiet_from_prefix_count run n (fun k earlier => counts k (earlier.trans
            (Nat.lt_succ_self n))) i) (counts n (Nat.lt_succ_self n)) best rejected
        exact ⟨n,Nat.lt_succ_self n,t,p,packet,tail,event,head,cause⟩
    · obtain ⟨j,earlier,witness⟩ := ih (fun k before => counts k (before.trans (Nat.lt_succ_self n))) safe
      exact ⟨j,earlier.trans (Nat.lt_succ_self n),witness⟩

/-- Under the probe count on the earlier prefix, a Connect staged on
Rejected requires a prior serviced same-core Test at a saved Basic candidate,
or a prior successor announcement on Rejected at this endpoint. -/
theorem rejected_connect_staging_has_earlier_test_or_announcement
    (run : r.IsExecution (network G)) {n i a t p l} (event : r.events.get? n = some (a,t))
    (counts : ∀ j < n, ProbeMessageInvariant G (r.stateAt j))
    (absent : (p,Packet.connect l) ∉ (r.stateAt n (.inl i)).outbox)
    (staged : (p,Packet.connect l) ∈ (t (.inl i)).outbox)
    (rejected : (r.stateAt n (.inl i)).status p = .rejected) :
    (∃ j < n, ∃ u q k f tail, r.events.get? j = some (.internal i (),u) ∧
      (r.stateAt j (.inl i)).inbox = (q,.test k f) :: tail ∧
      RejectedBestCause (G.incident i) G.weight {r.stateAt j (.inl i) with inbox := tail} q (.test k f)) ∨
    (∃ j < n, ∃ u q k tail, r.events.get? j = some (.internal i (),u) ∧
      (r.stateAt j (.inl i)).inbox = (q,.connect k) :: tail ∧
      let woken := wake (G.incident i) G.weight {r.stateAt j (.inl i) with inbox := tail}
      woken.level ≤ k ∧ woken.status q = .rejected) := by
  have best := rejected_connect_staging_uses_best_hop run event absent staged rejected
  have bestUnsafe : ¬ BestHopUnrejected (r.stateAt n (.inl i)) := fun safe => safe p best rejected
  obtain ⟨j,before,u,q,packet,tail,service,head,cause⟩ := unsafe_best_has_earlier_trigger run n i counts bestUnsafe
  cases cause with
  | @test k f best basic quiet ready same =>
    exact Or.inl ⟨j,before,u,q,k,f,tail,service,head,.test best basic quiet ready same⟩
  | @report v marked child improvement =>
    obtain ⟨h,earlier,z,k,rest,announce,earlierHead,guards⟩ :=
      inbox_rejected_report_has_earlier_rejected_announcement run (head ▸ List.mem_cons_self ..) marked
    exact Or.inr ⟨h,earlier.trans before,z,q,k,rest,announce,earlierHead,guards⟩


/-- For the same-core Test branch, an actual earlier improving Accept
chose the Basic best hop, while the receiving node already had the core
matched by the incoming Test. The candidate's lifetime has no installation. -/
theorem same_core_test_of_basic_best_has_accept (run : r.IsExecution (network G))
    {n i p l f t tail} (_event : r.events.get? n = some (.internal i (),t))
    (head : (r.stateAt n (.inl i)).inbox = (p,.test l f) :: tail)
    (cause : RejectedBestCause (G.incident i) G.weight
      {r.stateAt n (.inl i) with inbox := tail} p (.test l f)) :
    ∃ name j, j < n ∧ f = some name ∧ (r.stateAt j (.inl i)).core = some name ∧
      ∃ u rest, r.events.get? j = some (.internal i (),u) ∧
        (r.stateAt j (.inl i)).inbox = (p,.accept) :: rest ∧
        improves (some (G.weight p)) (r.stateAt j (.inl i)).bestWeight = true ∧
        Nonempty (AcceptExchange G r j i p) ∧ BasicBestWindow r j n i p ∧
        ∃ s < n, ∃ v, r.events.get? s = some (.send (G.reverse p) (.test l f),v) := by
  have mem : (p,Packet.test l f) ∈ (r.stateAt n (.inl i)).inbox := head ▸ List.mem_cons_self ..
  cases cause with
  | test best basic _ _ same =>
    have named : ∃ name, f = some name := by
      cases eq : f with
      | none => exact (inbox_test_has_name run mem eq).elim
      | some name => exact ⟨name,rfl⟩
    obtain ⟨name,rfl⟩ := named
    have well : SleepingCore {r.stateAt n (.inl i) with inbox := tail} :=
      sleeping_core_invariant.stateAt run n i
    have core := (wake_stored_core well same.symm).1
    obtain ⟨j,before,u,rest,accepted,acceptHead,improved,exchange,window⟩ :=
      basic_best_has_accept run n best basic
    have sameCore := (window n before le_rfl).2.2.1
    obtain ⟨_,d,deliveredEarlier,v,delivered⟩ := inbox_packet_has_receive run n mem
    obtain ⟨s,sentEarlier,z,sent,_⟩ :=
      PointToPoint.network_receive_has_earlier_send (endpoints G) r (G.reverse p) run delivered
    exact ⟨name,j,before,rfl,sameCore.symm.trans core,u,rest,accepted,acceptHead,improved,
      exchange,window,s,sentEarlier.trans deliveredEarlier,z,sent⟩


/-- A Test of the saved Basic candidate that matches the receiving core
requires an installation in one of the two preceding message histories.
Either the requester changed epoch between its probe and Accept, or the peer
changed core between the foreign reply service and its matching Test send. -/
theorem same_core_test_of_basic_best_requires_initiate (run : r.IsExecution (network G))
    {n i p l f t tail} (event : r.events.get? n = some (.internal i (),t))
    (head : (r.stateAt n (.inl i)).inbox = (p,.test l f) :: tail)
    (cause : RejectedBestCause (G.incident i) G.weight
      {r.stateAt n (.inl i) with inbox := tail} p (.test l f)) :
    ∃ j < n, ∃ x : AcceptExchange G r j i p,
      ∃ s < n, ∃ v, r.events.get? s = some (.send (G.reverse p) (.test l f),v) ∧
        ((∃ k, x.testSend ≤ k ∧ k < j ∧ ∃ u q level core mode rest,
          r.events.get? k = some (.internal i (),u) ∧
          (r.stateAt k (.inl i)).inbox = (q,.initiate level core mode) :: rest) ∨
        (∃ k, min x.replyService s ≤ k ∧ k < max x.replyService s ∧
          ∃ u q level core mode rest,
            r.events.get? k = some (.internal (G.target p) (),u) ∧
            (r.stateAt k (.inl (G.target p))).inbox = (q,.initiate level core mode) :: rest)) := by
  obtain ⟨name,j,before,rfl,oldCore,_,_,_,_,_,⟨exchange⟩,_,s,sBefore,v,sent⟩ :=
    same_core_test_of_basic_best_has_accept run event head cause
  refine ⟨j,before,exchange,s,sBefore,v,sent,?_⟩
  by_cases matchesCore : exchange.testCore = some name
  · right
    let peer := G.target p
    have now := (sent_test_has_current_metadata run sent).2
    rw [G.source_reverse] at now
    have wakeCore (state : State Port) :
        (wake (G.incident peer) G.weight state).core = state.core := by
      unfold wake
      split
      · split <;> rfl
      · rfl
    have foreign := exchange.replyForeign
    rw [matchesCore,wakeCore] at foreign
    rcases le_total exchange.replyService s with ordered | ordered
    · have changed : (r.stateAt s (.inl peer)).core ≠
          (r.stateAt exchange.replyService (.inl peer)).core := by
        rw [now]
        exact foreign
      simpa only [min_eq_left ordered,max_eq_right ordered] using
        core_change_requires_installation run ordered changed
    · have changed : (r.stateAt exchange.replyService (.inl peer)).core ≠
          (r.stateAt s (.inl peer)).core := by
        rw [now]
        exact Ne.symm foreign
      simpa only [min_eq_right ordered,max_eq_left ordered] using
        core_change_requires_installation run ordered changed
  · exact Or.inl (exchange.tag_change_requires_installation run
      (Or.inr (fun same => matchesCore (same.symm.trans oldCore))))


/-- Refine the two installation histories on a nondecreasing prefix. If the
original requester metadata is still current at Accept, the peer either
left the matching core after sending its Test or entered it at the same
level after processing the earlier foreign probe. -/
theorem same_core_basic_test_classifies_installation (run : r.IsExecution (network G))
    {n i p l f t tail} (event : r.events.get? n = some (.internal i (),t))
    (head : (r.stateAt n (.inl i)).inbox = (p,.test l f) :: tail)
    (cause : RejectedBestCause (G.incident i) G.weight
      {r.stateAt n (.inl i) with inbox := tail} p (.test l f))
    (noDrop : ∀ k < n, ∀ x : Node,
      (r.stateAt k (.inl x)).level ≤ (r.stateAt (k+1) (.inl x)).level) :
    ∃ name j, j < n ∧ f = some name ∧ ∃ x : AcceptExchange G r j i p,
      ∃ s < n, ∃ v, r.events.get? s = some (.send (G.reverse p) (.test l f),v) ∧
        ((∃ k, x.testSend ≤ k ∧ k < j ∧ ∃ u q level core mode rest,
          r.events.get? k = some (.internal i (),u) ∧
          (r.stateAt k (.inl i)).inbox = (q,.initiate level core mode) :: rest) ∨
        (∃ k, s ≤ k ∧ k < x.replyService ∧ ∃ u q level core mode rest,
          core ≠ name ∧ r.events.get? k = some (.internal (G.target p) (),u) ∧
          (r.stateAt k (.inl (G.target p))).inbox = (q,.initiate level core mode) :: rest ∧
          (r.stateAt x.replyService (.inl (G.target p))).core = some core) ∨
        (∃ k, x.replyService ≤ k ∧ k < s ∧ ∃ u q mode rest,
          r.events.get? k = some (.internal (G.target p) (),u) ∧
          (r.stateAt k (.inl (G.target p))).inbox = (q,.initiate l name mode) :: rest ∧
          (r.stateAt k (.inl (G.target p))).core ≠ some name ∧
          (r.stateAt k (.inl (G.target p))).level = l ∧ (u (.inl (G.target p))).level = l)) := by
  obtain ⟨name,j,before,rfl,oldCore,_,_,_,_,_,⟨exchange⟩,window,s,sBefore,v,sent⟩ :=
    same_core_test_of_basic_best_has_accept run event head cause
  refine ⟨name,j,before,rfl,exchange,s,sBefore,v,sent,?_⟩
  by_cases changed : (r.stateAt j (.inl i)).level ≠ exchange.testLevel ∨
      (r.stateAt j (.inl i)).core ≠ exchange.testCore
  · exact Or.inl (exchange.tag_change_requires_installation run changed)
  · right
    push Not at changed
    obtain ⟨probeLevel,probeCore⟩ := changed
    have probeName : exchange.testCore = some name := probeCore.symm.trans oldCore
    let peer := G.target p
    have currentPeer := sent_test_has_current_metadata run sent
    rw [G.source_reverse] at currentPeer
    have wakeCore (state : State Port) :
        (wake (G.incident peer) G.weight state).core = state.core := by
      unfold wake
      split
      · split <;> rfl
      · rfl
    have foreign := exchange.replyForeign
    rw [probeName,wakeCore] at foreign
    have awakeLevel (a : Node) (k : Nat) (rest : List (Port × Packet)) :
        (wake (G.incident a) G.weight {r.stateAt k (.inl a) with inbox := rest}).level =
          (r.stateAt k (.inl a)).level := by
      apply wake_keeps_level_of_sleep_zero
      intro asleep
      exact coreless_level_invariant.stateAt run k a (sleeping_core_invariant.stateAt run k a asleep)
    have replyReady := exchange.replyReady
    rw [awakeLevel] at replyReady
    rcases le_total exchange.replyService s with late | early
    · right
      have ready : l ≤ (r.stateAt n (.inl i)).level := by
        cases cause with
        | test _ _ _ ready _ =>
          exact ready.trans_eq (awakeLevel i n tail)
      have savedLevel := (window n before le_rfl).2.2.2.1
      have lower : l ≤ (r.stateAt exchange.replyService (.inl peer)).level :=
        ready.trans (savedLevel.trans probeLevel).le |>.trans replyReady
      have orderedLevels {a b : Nat} (ordered : a ≤ b) : b ≤ n → ∀ node : Node,
          (r.stateAt a (.inl node)).level ≤ (r.stateAt b (.inl node)).level := by
        induction ordered with
        | refl => exact fun _ _ => le_rfl
        | @step k _ ih =>
          intro limit node
          exact (ih (Nat.le_of_succ_le limit) node).trans
            (noDrop k (Nat.lt_of_succ_le limit) node)
      obtain ⟨k,start,finish,u,q,level,mode,rest,installed,front,previous,_,installedLevel⟩ :=
        enter_core_has_initiate run late (Ne.symm foreign) currentPeer.2
      have beforeStage := (orderedLevels start (finish.trans sBefore).le peer)
      have beforeSend := (orderedLevels finish.le sBefore.le peer)
      have post : r.stateAt (k+1) = u := by simp only [Path.stateAt,installed]
      have postLower := orderedLevels (start.trans (Nat.le_succ k)) (finish.trans sBefore) peer
      have postUpper := orderedLevels (show k+1 ≤ s from finish) sBefore.le peer
      rw [post] at postLower postUpper
      dsimp only [peer] at lower beforeStage beforeSend postLower postUpper
      have levelBefore : (r.stateAt k (.inl peer)).level = l := by
        dsimp only [peer]
        omega
      have levelAfter : (u (.inl peer)).level = l := by
        dsimp only [peer]
        omega
      have sameLevel : level = l := installedLevel.symm.trans levelAfter
      rw [sameLevel] at front
      exact ⟨k,start,finish,u,q,mode,rest,installed,front,previous,levelBefore,levelAfter⟩
    · left
      have request : r.events.get? exchange.testSend =
          some (.send p (.test exchange.testLevel (some name)),exchange.afterTestSend) := by
        rw [← probeName]
        exact exchange.testSendEvent
      have positive := (sent_test_has_core_seed run request).positive_level_and_edge.1
      have peerNamed : ∃ other, (r.stateAt exchange.replyService (.inl peer)).core = some other := by
        cases eq : (r.stateAt exchange.replyService (.inl peer)).core with
        | none =>
          have zero := coreless_level_invariant.stateAt run exchange.replyService peer eq
          exact (Nat.not_lt_of_ge (replyReady.trans_eq zero) positive).elim
        | some other => exact ⟨other,rfl⟩
      obtain ⟨other,tag⟩ := peerNamed
      have distinct : other ≠ name := by
        intro same
        exact foreign (same ▸ tag.symm)
      have old : (r.stateAt s (.inl peer)).core ≠ some other := by
        rw [currentPeer.2]
        intro same
        exact distinct (Option.some.inj same).symm
      obtain ⟨k,start,finish,u,q,level,mode,rest,installed,front,_,_,_⟩ :=
        enter_core_has_initiate run early old tag
      exact ⟨k,start,finish,u,q,level,other,mode,rest,distinct,installed,front,tag⟩


end DistributedAlgorithms.GHS.Protocol

