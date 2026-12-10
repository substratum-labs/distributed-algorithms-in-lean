import DistributedAlgorithms.IOA.AsyncGHSBranchPromotion
import DistributedAlgorithms.IOA.AsyncGHSInitiateOrigin
import DistributedAlgorithms.IOA.AsyncGHSOutboxDrain
import DistributedAlgorithms.IOA.AsyncGHSCoreConnectivity

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

def BranchControl : Packet → Prop
  | .connect _ | .initiate .. => True
  | _ => False

private theorem wake_stages_connect {ports : List Port} {w : Port → Nat} {s : State Port}
    {e : Port} (asleep : s.phase = .asleep) (chosen : least w ports = some e) :
    (e,Packet.connect 0) ∈ (wake ports w s).outbox := by
  simp [wake,asleep,chosen,emit,select]

private theorem connect_retains_wake_outbox {ports : List Port} {w : Port → Nat} {s : State Port}
    {p e : Port} {l : Nat} {packet : Packet}
    (queued : (e,packet) ∈ (wake ports w s).outbox) :
    (e,packet) ∈ (receiveConnect ports w s p l).outbox := by
  unfold receiveConnect
  dsimp only
  split
  · split
    · exact queued
    · split <;> exact List.mem_append_left _ queued
  · split
    · exact queued
    · exact List.mem_append_left _ queued

private theorem follow_stages_connect {s : State Port} {e : Port}
    (before : s.status e ≠ .branch) (best : s.bestHop = some e) :
    (e,Packet.connect s.level) ∈ (followBest s).outbox := by
  simp [followBest,best,before,emit,select]

private theorem absorption_stages_initiate {ports : List Port} {w : Port → Nat}
    {s : State Port} {e : Port} {level : Nat}
    (lower : level < (wake ports w s).level) (core : (wake ports w s).core ≠ none) :
    ∃ l f m, (e,Packet.initiate l f m) ∈ (receiveConnect ports w s e level).outbox := by
  unfold receiveConnect
  dsimp only
  rw [ite_eq_left lower]
  split
  · rename_i empty
    exact (core empty).elim
  · split
    · exact ⟨_,_,.searching,List.mem_append_right _ (List.mem_cons_self ..)⟩
    · exact ⟨_,_,.settled,List.mem_append_right _ (List.mem_cons_self ..)⟩

private theorem parent_report_stages_connect {s : State Port} {e p : Port} {v : Option Nat}
    (old : s.status e ≠ .branch) (best : s.bestHop = some e)
    (parent : s.parent = some p) (phase : s.phase ≠ .searching)
    (improvement : improves s.bestWeight v = true) :
    (e,Packet.connect s.level) ∈ (receiveReport s p v).outbox := by
  unfold receiveReport
  rw [ite_eq_right (not_not_intro parent), ite_eq_right phase, ite_eq_left improvement]
  exact follow_stages_connect old best

variable [DecidableEq Node]

theorem new_branch_stages_connect_or_absorbs (run : r.IsExecution (network G))
    {n i e a t} (event : r.events.get? n = some (a,t))
    (old : (r.stateAt n (.inl i)).status e ≠ .branch)
    (new : (t (.inl i)).status e = .branch) :
    (∃ l, (e,Packet.connect l) ∈ (t (.inl i)).outbox) ∨
      (∃ k tail l f mode, a = .internal i () ∧
        (r.stateAt n (.inl i)).inbox = (e,.connect k) :: tail ∧
        k < (wake (G.incident i) G.weight {r.stateAt n (.inl i) with inbox := tail}).level ∧
        (e,Packet.initiate l f mode) ∈ (t (.inl i)).outbox) := by
  let s : State Port := r.stateAt n (.inl i)
  have part : Participates (process G i) s a (t (.inl i)) := (run.2 n a t event).2 (.inl i)
  unfold Participates at part
  split at part
  · exact (old ((congrArg (fun u : State Port => u.status e) part).symm.trans new)).elim
  · have move : localStep G i s a (t (.inl i)) := part
    cases a with
    | respond _ x => exact x.elim
    | invoke j x =>
      cases x
      obtain ⟨_,after⟩ := move
      rw [after] at new ⊢
      have wakes (u : State Port) (before : u.status e ≠ .branch)
          (marked : (wakeInput G i u).status e = .branch) :
          ∃ l, (e,Packet.connect l) ∈ (wakeInput G i u).outbox := by
        unfold wakeInput at marked ⊢
        by_cases stopped : u.stopped = true
        · simp only [ite_eq_left stopped] at marked
          exact (before marked).elim
        · simp only [ite_eq_right stopped] at marked ⊢
          obtain ⟨asleep,leastPort⟩ := wake_new_branch_witness marked before
          exact ⟨0,wake_stages_connect asleep leastPort⟩
      exact Or.inl (wakes s old new)
    | stop | receive =>
      obtain ⟨_,after⟩ := move
      exact (old (by simpa only [after] using new)).elim
    | send =>
      obtain ⟨_,_,_,_,after⟩ := move
      exact (old (by simpa only [after] using new)).elim
    | internal j x =>
      cases x
      obtain ⟨here,_,_,nonempty,_,_⟩ := move
      subst j
      cases head : s.inbox with
      | nil => exact (nonempty head).elim
      | cons entry tail =>
        obtain ⟨p,packet⟩ := entry
        have effect := service_head_effect run.2 event head
        let rest := {s with inbox := tail}
        let awake := wake (G.incident i) G.weight rest
        have marked : (dispatch (G.incident i) G.weight rest p packet).status e = .branch :=
          (congrArg (fun u : State Port => u.status e) effect).symm.trans new
        have cause := dispatch_new_branch_cause (s := rest) old marked
        cases cause with
        | wakeConnect asleep chosen =>
          rw [effect]
          exact Or.inl ⟨0,connect_retains_wake_outbox (wake_stages_connect asleep chosen)⟩
        | wakeTest asleep chosen =>
          have coreless := sleeping_core_invariant.stateAt run n i asleep
          rw [coreless_receiver_defers_test run event head coreless]
          exact Or.inl ⟨0,wake_stages_connect asleep chosen⟩
        | absorb lower =>
          have core : awake.core ≠ none := by
            intro empty
            have well : SleepingCore rest := sleeping_core_invariant.stateAt run n i
            cases before : s.core with
            | none =>
              have zero := coreless_level_invariant.stateAt run n i before
              have zeroAwake := (wake_coreless_level (ports := G.incident i) (w := G.weight)
                well before zero).2
              change _ < awake.level at lower
              rw [show awake.level = 0 from zeroAwake] at lower
              exact Nat.not_lt_zero _ lower
            | some f =>
              have isAwake : s.phase ≠ .asleep := by
                intro asleep
                have impossible := well asleep
                change s.core = none at impossible
                rw [before] at impossible
                cases impossible
              have same : awake.core = s.core := by
                dsimp [awake]
                rw [wake,ite_eq_right isAwake]
              rw [same,before] at empty
              cases empty
          obtain ⟨l,f,m,queued⟩ := absorption_stages_initiate lower core
          exact Or.inr ⟨_,tail,l,f,m,rfl,rfl,lower,effect.symm ▸ queued⟩
        | changeRoot best =>
          rw [effect]
          exact Or.inl ⟨s.level,follow_stages_connect old best⟩
        | parentReport best parent phase improvement =>
          rw [effect]
          exact Or.inl ⟨s.level,parent_report_stages_connect
            (s := rest) old best parent phase improvement⟩

theorem new_branch_stages_control (run : r.IsExecution (network G))
    {n i e a t} (event : r.events.get? n = some (a,t))
    (old : (r.stateAt n (.inl i)).status e ≠ .branch)
    (new : (t (.inl i)).status e = .branch) :
    ∃ packet, BranchControl packet ∧ (e,packet) ∈ (t (.inl i)).outbox := by
  rcases new_branch_stages_connect_or_absorbs run event old new with
    ⟨l,queued⟩ | ⟨k,tail,l,f,mode,service,head,lower,queued⟩
  · exact ⟨.connect l,True.intro,queued⟩
  · exact ⟨.initiate l f mode,True.intro,queued⟩

/-- Each current Branch mark traces to a real earlier event that staged
either Connect or Initiate on the marked port. -/
theorem branch_mark_has_control_staging (run : r.IsExecution (network G))
    (n : Nat) {i e} (branch : (r.stateAt n (.inl i)).status e = .branch) :
    ∃ j < n, ∃ a t packet, r.events.get? j = some (a,t) ∧ BranchControl packet ∧
      (e,packet) ∈ (t (.inl i)).outbox := by
  induction n with
  | zero =>
    have init : r.start (.inl i) = initial := run.1 (.inl i)
    simp [Path.stateAt,init,initial] at branch
  | succ k ih =>
    have extend (old : (r.stateAt k (.inl i)).status e = .branch) :
        ∃ j < k+1, ∃ a t packet, r.events.get? j = some (a,t) ∧ BranchControl packet ∧
          (e,packet) ∈ (t (.inl i)).outbox := by
      obtain ⟨j,earlier,witness⟩ := ih old
      exact ⟨j,earlier.trans (Nat.lt_succ_self k),witness⟩
    by_cases old : (r.stateAt k (.inl i)).status e = .branch
    · exact extend old
    · cases event : r.events.get? k with
      | none => exact extend (by simpa only [Path.stateAt,event] using branch)
      | some hit =>
        obtain ⟨a,t⟩ := hit
        have marked : (t (.inl i)).status e = .branch := by
          simpa only [Path.stateAt,event] using branch
        obtain ⟨packet,control,queued⟩ := new_branch_stages_control run event old marked
        exact ⟨k,Nat.lt_succ_self k,a,t,packet,event,control,queued⟩

/-- Forwarding onto a Branch port uses a direction that already sent a
Connect or Initiate before the forwarding handler ran. -/
theorem forward_initiate_has_earlier_control (run : r.IsExecution (network G))
    {n i e t} (event : r.events.get? n = some (.internal i (),t))
    (branch : (r.stateAt n (.inl i)).status e = .branch) :
    ∃ j < n, ∃ packet u, BranchControl packet ∧ r.events.get? j = some (.send e packet,u) := by
  have part : Participates (process G i) (r.stateAt n (.inl i)) (.internal i ()) (t (.inl i)) :=
    (run.2 n _ t event).2 (.inl i)
  have moved : localStep G i (r.stateAt n (.inl i)) (.internal i ()) (t (.inl i)) := by
    simpa [Participates,process,PointToPoint.role,PointToPoint.control] using part
  have empty := moved.2.2.2.2.1
  obtain ⟨k,earlier,a,u,packet,stage,control,queued⟩ :=
    branch_mark_has_control_staging run n branch
  have after : r.stateAt (k+1) = u := by simp only [Path.stateAt,stage]
  have still : (e,packet) ∈ (r.stateAt (k+1) (.inl i)).outbox := after.symm ▸ queued
  obtain ⟨j,_,before,v,sent⟩ := outgoing_disappearance_has_send run earlier still (by simp [empty])
  exact ⟨j,before,packet,v,control,sent⟩

/-- A first physical Initiate on a direction has its actual local handler
witness. If that handler relayed an Initiate, a physical Connect on the same
direction already preceded the relay. -/
theorem first_initiate_relay_has_connect (run : r.IsExecution (network G))
    {n e l f m t} (sent : r.events.get? n = some (.send e (.initiate l f m),t))
    (first : ∀ k < n, ∀ l' f' m' u,
      r.events.get? k ≠ some (.send e (.initiate l' f' m'),u)) :
    ∃ j < n, ∃ u p packet tail, r.events.get? j = some (.internal (G.source e) (),u) ∧
      (r.stateAt j (.inl (G.source e))).inbox = (p,packet) :: tail ∧
      InitiateOrigin (G.incident (G.source e)) G.weight
        {r.stateAt j (.inl (G.source e)) with inbox := tail} p packet e l f m ∧
      (∀ l' f' m', packet = .initiate l' f' m' →
        ∃ k < j, ∃ level v, r.events.get? k = some (.send e (.connect level),v)) := by
  obtain ⟨j,prior,u,p,packet,tail,event,head,cause⟩ := sent_initiate_has_origin run sent
  refine ⟨j,prior,u,p,packet,tail,event,head,cause,?_⟩
  intro l' f' m' relay
  subst packet
  cases cause with
  | forward _ branch _ =>
    obtain ⟨k,earlier,payload,v,control,actual⟩ := forward_initiate_has_earlier_control run event branch
    cases payload with
    | connect level => exact ⟨k,earlier,level,v,actual⟩
    | initiate level core mode => exact (first k (earlier.trans prior) level core mode v actual).elim
    | test | accept | reject | report | changeRoot => exact control.elim

/-- Each physically initiated undirected edge had a physical Connect earlier.
For the first Initiate on a direction, a relay gives a Connect in the same
direction, while absorption and announcement give one in the reverse direction. -/
theorem initiated_edge_has_prior_connection (run : r.IsExecution (network G))
    {n i j} (edge : InitiatedEdge G r n i j) :
    ∃ e, G.source e = i ∧ G.target e = j ∧
      ∃ a < n, ∃ l f m t, r.events.get? a = some (.send e (.initiate l f m),t) ∧
      ∃ k < a, ∃ p level u, (p = e ∨ p = G.reverse e) ∧
        r.events.get? k = some (.send p (.connect level),u) := by
  classical
  obtain ⟨e,source,target,a,before,l,f,m,t,sent⟩ := edge
  let isInitiate (idx : Nat) := ∃ l f m t, r.events.get? idx = some (.send e (.initiate l f m),t)
  have existsSend : ∃ idx, isInitiate idx := ⟨a,l,f,m,t,sent⟩
  have leastBefore : Nat.find existsSend < n := (Nat.find_min' existsSend ⟨l,f,m,t,sent⟩).trans_lt before
  obtain ⟨l',f',m',t',firstSent⟩ := Nat.find_spec existsSend
  have first : ∀ k < Nat.find existsSend, ∀ level name mode u,
      r.events.get? k ≠ some (.send e (.initiate level name mode),u) := by
    intro k earlier level name mode u hit
    exact (Nat.find_min' existsSend ⟨level,name,mode,u,hit⟩).not_gt earlier
  obtain ⟨b,beforeFirst,v,p,packet,tail,service,head,cause,relay⟩ :=
    first_initiate_relay_has_connect run firstSent first
  refine ⟨e,source,target,Nat.find existsSend,leastBefore,l',f',m',t',firstSent,?_⟩
  have atHead : (p,packet) ∈ (r.stateAt b (.inl (G.source e))).inbox :=
    head ▸ List.mem_cons_self ..
  have incoming {level : Nat}
      (mem : (e,Packet.connect level) ∈ (r.stateAt b (.inl (G.source e))).inbox) :
      ∃ k < Nat.find existsSend, ∃ p level u, (p = e ∨ p = G.reverse e) ∧
        r.events.get? k = some (.send p (.connect level),u) := by
    obtain ⟨_,delivery,previous,s,received⟩ := inbox_packet_has_receive run b mem
    obtain ⟨k,earlier,u,connected,_⟩ :=
      PointToPoint.network_receive_has_earlier_send (endpoints G) r (G.reverse e) run received
    exact ⟨k,earlier.trans (previous.trans beforeFirst),G.reverse e,level,u,Or.inr rfl,connected⟩
  cases cause with
  | forward =>
    obtain ⟨k,earlier,level,w,connected⟩ := relay _ _ _ rfl
    exact ⟨k,earlier.trans beforeFirst,e,level,w,Or.inl rfl,connected⟩
  | absorb => exact incoming atHead
  | announce => exact incoming atHead

/-- A directed link that has physically sent a Connect before this index. -/
def ConnectSentEdge (G : Links Node Port) (r : Path (Config Node Port) (Action Node Port))
    (n : Nat) (i j : Node) : Prop :=
  ∃ p, G.source p = i ∧ G.target p = j ∧
    ∃ k < n, ∃ level t, r.events.get? k = some (.send p (.connect level),t)

/-- Each path made of earlier Initiates is supported by an undirected path
of earlier Connect sends. Connect may be present before an edge enters the
Initiate history. -/
theorem initiated_paths_are_in_connect_history (run : r.IsExecution (network G))
    {n i j} (path : InitiatedConnected G r n i j) :
    Relation.EqvGen (ConnectSentEdge G r n) i j := by
  induction path with
  | rel i j edge =>
    obtain ⟨e,source,target,a,before,l,f,m,t,sent,k,prior,p,level,u,route,connection⟩ :=
      initiated_edge_has_prior_connection run edge
    rcases route with same | reversed
    · subst p
      exact .rel _ _ ⟨e,source,target,k,prior.trans before,level,u,connection⟩
    · subst p
      exact .symm _ _ (.rel _ _ ⟨G.reverse e,(G.source_reverse e).trans target,
        (G.target_reverse e).trans source,k,prior.trans before,level,u,connection⟩)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ left right => exact .trans _ _ _ left right


end DistributedAlgorithms.GHS.Protocol

