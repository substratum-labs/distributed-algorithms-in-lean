import DistributedAlgorithms.IOA.AsyncGHSAtomicDebitOccurrence
import DistributedAlgorithms.IOA.AsyncGHSInitiateStagingCount

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- The exact retained staging event of a physical Initiate. The
undrained window tracks the request up to the physical send. -/
structure AtomicInitiateStage (G : Links Node Port)
    (r : Path (Config Node Port) (Action Node Port))
    (p : Port) (l f : Nat) (mode : Mode) (sent : Nat) where
  physicalIndex : Nat
  post : Config Node Port
  before : physicalIndex < sent
  handled : r.events.get? physicalIndex = some (.internal (G.source p) (),post)
  absent : (p,Packet.initiate l f mode) ∉ (r.stateAt physicalIndex (.inl (G.source p))).outbox
  window : ∀ k, physicalIndex < k → k ≤ sent →
    (p,Packet.initiate l f mode) ∈ (r.stateAt k (.inl (G.source p))).outbox
  stableLevel : ∀ k, physicalIndex < k → k ≤ sent →
    (r.stateAt k (.inl (G.source p))).level = (post (.inl (G.source p))).level

noncomputable def AtomicInitiateStage.atomicIndex {p l f mode sent}
    (stage : AtomicInitiateStage G r p l f mode sent) : Nat :=
  r.localCount (atomicHandlerNetwork G) stage.physicalIndex

/-- A physical Initiate has an earlier handler and continuously
staged request, and its retained handler posts the request. -/
theorem physical_initiate_has_atomic_stage
    (run : r.IsExecution (network G)) {s p l f mode t}
    (sent : r.events.get? s = some (.send p (.initiate l f mode),t)) :
    ∃ stage : AtomicInitiateStage G r p l f mode s,
      (p,Packet.initiate l f mode) ∈
        atomicHandlerBatch G (projectAtomic G r) (G.source p) stage.atomicIndex := by
  obtain ⟨j,earlier,a,u,event,absent,window⟩ :=
    staged_packet_has_stable_window run s (sent_packet_in_outbox run sent)
  have next : r.stateAt (j+1) = u := by simp only [Path.stateAt,event]
  have queued := next ▸ (window (j+1) (Nat.lt_succ_self j) earlier).1
  have part : Participates (process G (G.source p)) (r.stateAt j (.inl (G.source p))) a
      (u (.inl (G.source p))) := (run.2 j a u event).2 (.inl (G.source p))
  unfold Participates at part
  split at part
  · exact (absent (part ▸ queued)).elim
  · have move : localStep G (G.source p) (r.stateAt j (.inl (G.source p))) a
        (u (.inl (G.source p))) := part
    rcases local_outbox_origin (cause := fun current q msg =>
      InitiateOrigin (G.incident (G.source p)) G.weight current q msg p l f mode)
      (fun _ => wake_no_initiate) (fun _ _ _ => dispatch_initiate_origin)
      move queued with old | ⟨q,msg,tail,rfl,head,_⟩
    · exact (absent old).elim
    · refine ⟨⟨j,u,earlier,event,absent,fun k past upto => (window k past upto).1,
        fun k past upto => (window k past upto).2.1⟩,?_⟩
      change (p,Packet.initiate l f mode) ∈ atomicHandlerBatch G (projectAtomic G r)
        (G.source p) (r.localCount (atomicHandlerNetwork G) j)
      rwa [atomic_batch_matches_handler_outbox run event]

private theorem physical_stage_before_implies_atomic_before {p l f mode a l' f' mode' b}
    (first : AtomicInitiateStage G r p l f mode a)
    (second : AtomicInitiateStage G r p l' f' mode' b)
    (before : first.physicalIndex < second.physicalIndex) : first.atomicIndex < second.atomicIndex := by
  have flag : signature (atomicHandlerNetwork G) (.internal (G.source p) ()) = true := rfl
  have successor : r.localCount (atomicHandlerNetwork G) (first.physicalIndex+1) =
      first.atomicIndex + 1 := by
    simp [AtomicInitiateStage.atomicIndex,Path.localCount,Word.rank,first.handled,flag]
  apply Nat.lt_of_succ_le
  rw [Nat.succ_eq_add_one,← successor]
  exact Word.rank_mono _ before

/-- On one directed port, two physical Initiates sharing the retained
staging event are the same send, even with equal packet payloads. -/
theorem AtomicInitiateStage.same_atomic_index_implies_same_send
    (run : r.IsExecution (network G)) {p l f mode a l' f' mode' b t u}
    (first : AtomicInitiateStage G r p l f mode a)
    (second : AtomicInitiateStage G r p l' f' mode' b)
    (sentA : r.events.get? a = some (.send p (.initiate l f mode),t))
    (sentB : r.events.get? b = some (.send p (.initiate l' f' mode'),u))
    (same : first.atomicIndex = second.atomicIndex) : a = b := by
  rcases lt_trichotomy first.physicalIndex second.physicalIndex with early | equal | late
  · exact ((physical_stage_before_implies_atomic_before first second early).ne same).elim
  · have beforeB := equal.symm ▸ second.before
    have windowB := fun h (past : first.physicalIndex < h) upto =>
      second.window h (equal ▸ past) upto
    exact initiate_sends_with_common_staging_are_equal run first.before beforeB
      sentA sentB first.window windowB
  · exact ((physical_stage_before_implies_atomic_before second first late).ne same.symm).elim

/-- A single physical send has a unique retained staging event:
if one proposed stage is earlier, its request is already queued
when the later proposed stage requires that same request to be absent. -/
theorem AtomicInitiateStage.same_send_implies_same_atomic_index {p l f mode sent}
    (first second : AtomicInitiateStage G r p l f mode sent) :
    first.atomicIndex = second.atomicIndex := by
  rcases lt_trichotomy first.physicalIndex second.physicalIndex with early | equal | late
  · exact (second.absent (first.window _ early second.before.le)).elim
  · simp only [AtomicInitiateStage.atomicIndex,equal]
  · exact (first.absent (second.window _ late first.before.le)).elim

private theorem CountedDebitOrigin.answering_search_mode_and_level {i n}
    (origin : CountedDebitOrigin G r i n) :
    G.source origin.debit.port = i ∧ origin.epoch.mode = .searching ∧
      origin.epoch.level = (r.stateAt origin.epoch.requestSend (.inl i)).level := by
  obtain ⟨p,l,f,t,sent,owner,level⟩ := origin.counted
  have action := congrArg Prod.fst (Option.some.inj (sent.symm.trans origin.epoch.sendEvent))
  obtain ⟨port,packet⟩ := PointToPoint.Action.send.inj action
  obtain ⟨tag,_,mode⟩ := Packet.initiate.inj packet
  exact ⟨port ▸ owner,mode.symm,tag.symm.trans level⟩

/-- An exact counted Report origin has a retained posting stage
whose actual output entry satisfies the local credit predicate. -/
theorem CountedDebitOrigin.has_atomic_credit_stage {i n}
    (origin : CountedDebitOrigin G r i n) (run : r.IsExecution (network G)) :
    ∃ stage : AtomicInitiateStage G r origin.debit.port origin.epoch.level origin.epoch.core
        origin.epoch.mode origin.epoch.requestSend,
      let q := projectAtomic G r
      let entry := (origin.debit.port,Packet.initiate origin.epoch.level origin.epoch.core origin.epoch.mode)
      entry ∈ atomicHandlerBatch G q i stage.atomicIndex ∧
        childSearchAt ((q.stateAt (stage.atomicIndex+1)).localState i).level entry = true := by
  obtain ⟨stage,posted⟩ := physical_initiate_has_atomic_stage run origin.epoch.sendEvent
  obtain ⟨owner,mode,senderLevel⟩ := origin.answering_search_mode_and_level
  have stable := stage.stableLevel _ stage.before le_rfl
  have actualLevel : origin.epoch.level = (stage.post (.inl i)).level := by
    calc
      _ = (r.stateAt origin.epoch.requestSend (.inl i)).level := senderLevel
      _ = (r.stateAt origin.epoch.requestSend (.inl (G.source origin.debit.port))).level :=
        congrArg (fun x => (r.stateAt origin.epoch.requestSend (.inl x)).level) owner.symm
      _ = (stage.post (.inl (G.source origin.debit.port))).level := stable
      _ = (stage.post (.inl i)).level := congrArg (fun x => (stage.post (.inl x)).level) owner
  have projected := (r.project_event_iff (atomicHandlerNetwork G) (atomicHandlerView G) _ _ _).2
    ⟨stage.physicalIndex,stage.post,stage.handled,rfl,rfl,rfl⟩
  have after : (projectAtomic G r).stateAt (stage.atomicIndex+1) = atomicHandlerView G stage.post := by
    simp only [projectAtomic,Path.stateAt, show
      (r.project (atomicHandlerNetwork G) (atomicHandlerView G)).events.get? stage.atomicIndex =
        some (.internal (G.source origin.debit.port) (),atomicHandlerView G stage.post) from projected]
  refine ⟨stage,?_,?_⟩
  · simpa only [owner] using posted
  · rw [after]
    change childSearchAt (stage.post (.inl i)).level
      (origin.debit.port,Packet.initiate origin.epoch.level origin.epoch.core origin.epoch.mode) = true
    simp only [childSearchAt,mode,actualLevel,beq_self_eq_true]

private theorem stage_key_eq_implies_same_physical_send
    (run : r.IsExecution (network G)) {p q l f mode a l' f' mode' b t u}
    (first : AtomicInitiateStage G r p l f mode a)
    (second : AtomicInitiateStage G r q l' f' mode' b)
    (sentA : r.events.get? a = some (.send p (.initiate l f mode),t))
    (sentB : r.events.get? b = some (.send q (.initiate l' f' mode'),u))
    (same : (p,first.atomicIndex) = (q,second.atomicIndex)) : a = b := by
  obtain ⟨port,index⟩ := Prod.mk.inj same
  subst q
  exact first.same_atomic_index_implies_same_send run second sentA sentB index

/-- Reusing the same earlier credit port and retained event for two
physical debit occurrences at one process forces a strictly earlier
attempted debit at zero in the atomic history. -/
theorem counted_atomic_credit_collision_requires_prior_zero
    (run : r.IsExecution (network G)) {i n m} (earlier : n < m)
    (first : CountedDebitOrigin G r i n) (second : CountedDebitOrigin G r i m)
    (stageA : AtomicInitiateStage G r first.debit.port first.epoch.level first.epoch.core
      first.epoch.mode first.epoch.requestSend)
    (stageB : AtomicInitiateStage G r second.debit.port second.epoch.level second.epoch.core
      second.epoch.mode second.epoch.requestSend)
    (same : (first.debit.port,stageA.atomicIndex) = (second.debit.port,stageB.atomicIndex))
    (counts : ∀ k < m, ProbeMessageInvariant G (r.stateAt k)) :
    ∃ k < r.localCount (atomicHandlerNetwork G) m, ∃ actor,
      atomicUnmatchedDebit (projectAtomic G r) actor k = 1 := by
  have sameSend := stage_key_eq_implies_same_physical_send run stageA stageB
    first.epoch.sendEvent second.epoch.sendEvent same
  obtain ⟨k,past,actor,zero,⟨debit⟩⟩ :=
    repeated_request_debit_requires_earlier_zero_debit run earlier first.debit second.debit
      first.epoch second.epoch sameSend counts
  have flag : signature (atomicHandlerNetwork G) (.internal actor ()) = true := rfl
  have successor : r.localCount (atomicHandlerNetwork G) (k+1) =
      r.localCount (atomicHandlerNetwork G) k + 1 := by
    simp [Path.localCount,Word.rank,debit.serviceEvent,flag]
  have before : r.localCount (atomicHandlerNetwork G) k < r.localCount (atomicHandlerNetwork G) m := by
    have later : r.localCount (atomicHandlerNetwork G) (k+1) ≤
        r.localCount (atomicHandlerNetwork G) m := Word.rank_mono _ past
    omega
  have erased := inbox_occurrences_erase G run actor k
  rw [debit.head,List.map_cons] at erased
  have indicator := physical_child_report_is_atomic_debit (G := G) run
    (show ChildReportDebit r actor k from
      ⟨debit.port,debit.value,debit.serviceState,_,debit.serviceEvent,erased.symm,debit.nonparent⟩)
  refine ⟨r.localCount (atomicHandlerNetwork G) k,before,actor,?_⟩
  unfold atomicUnmatchedDebit
  rw [show (projectAtomic G r).stateAt (r.localCount (atomicHandlerNetwork G) k) = _ from
    (atomic_handler_execution run).2 k]
  change (if (r.stateAt k (.inl actor)).reportsDue = 0 then _ else _) = 1
  simp [zero,indicator]


end DistributedAlgorithms.GHS.Protocol

