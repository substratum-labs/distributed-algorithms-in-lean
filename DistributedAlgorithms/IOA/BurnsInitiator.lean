import DistributedAlgorithms.IOA.BurnsLineReplay
import DistributedAlgorithms.IOA.FairExtension

namespace DistributedAlgorithms.Burns

open IOA

variable {State Message Private : Type}
variable {P : Protocol State Message Private}

theorem execution_cut_of_legal {S Act : Type} {A : Automaton S Act} {r : Path S Act}
    (sourceLegal : r.Legal A) (n : Nat) :
    ∃ t, Execution A r.start ((r.events.finiteCut n).map Prod.fst) t := by
  let q := Path.ofList r.start (r.events.finiteCut n)
  have agree i (hi : i < n) : q.events.get? i = r.events.get? i := by
    simp [q, Path.ofList, Word.ofList, Word.get?_finiteCut, hi]
  have legal : q.Legal A := by
    intro i a t hit
    change (r.events.finiteCut n)[i]? = some (a,t) at hit
    rw [Word.get?_finiteCut] at hit
    split at hit
    next hi =>
      rw [Path.stateAt_eq_of_prefix (r := q) (q := r) rfl i (fun j hj => agree j (hj.trans hi))]
      exact sourceLegal i a t hit
    next => contradiction
  exact ⟨_,Path.toExecution legal rfl⟩

theorem cut_member_iff {S Act : Type} {r : Path S Act} {n : Nat} {a : Act} :
    a ∈ (r.events.finiteCut n).map Prod.fst ↔
      ∃ i < n, ∃ s, r.events.get? i = some (a,s) := by
  constructor
  · intro member
    obtain ⟨⟨_,s⟩,inCut,rfl⟩ := List.mem_map.mp member
    obtain ⟨i,pos⟩ := List.mem_iff_getElem?.1 inCut
    rw [Word.get?_finiteCut] at pos
    split at pos
    next bound => exact ⟨i,bound,s,pos⟩
    next => contradiction
  · rintro ⟨i,bound,s,pos⟩
    apply List.mem_map.mpr
    refine ⟨(a,s),List.mem_iff_getElem?.2 ⟨i,?_⟩,rfl⟩
    simp [Word.get?_finiteCut,bound,pos]

def StopFree {n : Nat} (r : Path (Config (Fin n) State Message) (Act (Fin n) Message Private)) : Prop :=
  ∀ k i t, r.events.get? k ≠ some (.stop i,t)

def singletonID (id : Nat) (_ : Fin 1) : Nat := id

private theorem no_receives_before_first_send {n : Nat} [NeZero n] {uid : Fin n → Nat}
    {r : Path (Config (Fin n) State Message) (Act (Fin n) Message Private)}
    (run : r.IsExecution (network P ringTarget uid)) {k : Nat}
    (noneEarlier : ∀ j < k, ¬ ∃ e msg t, r.events.get? j = some (.send e msg,t))
    {i : Nat} (bound : i ≤ k) {e : Edge (Fin n)} {msg : Message} {t}
    (receive : r.events.get? i = some (.receive e msg,t)) : False := by
  let _ : Nonempty Message := ⟨msg⟩
  obtain ⟨j,before,s,sent,_⟩ :=
    PointToPoint.network_receive_has_earlier_send (endpoints P ringTarget uid) r e run receive
  exact noneEarlier j (before.trans_le bound) ⟨e,msg,s,sent⟩

/-- A first send on any failure-free singleton run already witnesses a
one-message open-line execution. No delivery can precede that send. -/
theorem initiates_of_sends {id : Nat}
    {r : Path (Config (Fin 1) State Message) (Act (Fin 1) Message Private)}
    (run : r.IsExecution (network P ringTarget (singletonID id))) (noStops : StopFree r)
    (sent : ∃ k e msg t, r.events.get? k = some (.send e msg,t)) :
    LineCost P (singletonID id) 1 := by
  classical
  let k := Nat.find sent
  obtain ⟨e,msg,s,first⟩ := Nat.find_spec sent
  have earlier : ∀ j < k, ¬ ∃ e msg t, r.events.get? j = some (.send e msg,t) :=
    fun j less => Nat.find_min sent less
  obtain ⟨t,exec⟩ := execution_cut_of_legal run.2 (k+1)
  refine ⟨r.start,t,_,run.1,exec,?_,?_⟩
  · intro a member
    obtain ⟨j,bound,u,event⟩ := cut_member_iff.1 member
    cases a with
    | receive e msg => exact (no_receives_before_first_send run earlier (by omega) event).elim
    | stop i => exact (noStops j i u event).elim
    | invoke i v => exact v.elim
    | send | respond | internal => trivial
  · apply List.countP_pos_iff.2
    exact ⟨.send e msg,cut_member_iff.2 ⟨k,Nat.lt_succ_self _,s,first⟩,rfl⟩

private theorem silent_announcement {id : Nat}
    {r : Path (Config (Fin 1) State Message) (Act (Fin 1) Message Private)}
    (run : r.IsExecution (network P ringTarget (singletonID id))) (noStops : StopFree r)
    (cannot : ¬ LineCost P (singletonID id) 1)
    (leader : ∃ k t, r.events.get? k = some (.respond 0 (),t)) :
    ∃ s t actions, (network P ringTarget (singletonID id)).initial s ∧
      Execution (network P ringTarget (singletonID id)) s actions t ∧
      (∀ action ∈ actions, boundaryQuiet insideLine action) ∧ .respond 0 () ∈ actions := by
  obtain ⟨k,s,output⟩ := leader
  obtain ⟨t,exec⟩ := execution_cut_of_legal run.2 (k+1)
  refine ⟨r.start,t,_,run.1,exec,?_,cut_member_iff.2 ⟨k,Nat.lt_succ_self _,s,output⟩⟩
  have noSend : ∀ j, ¬ ∃ e msg t, r.events.get? j = some (.send e msg,t) := by
    rintro j ⟨e,msg,t,event⟩
    exact cannot (initiates_of_sends run noStops ⟨j,e,msg,t,event⟩)
  intro a member
  obtain ⟨j,_,u,event⟩ := cut_member_iff.1 member
  cases a with
  | receive e msg =>
    exact (no_receives_before_first_send run (fun k _ => noSend k) (le_refl j) event).elim
  | stop i => exact (noStops j i u event).elim
  | invoke i v => exact v.elim
  | send | respond | internal => trivial

/-- If each singleton has a failure-free announcing run, and election
safety holds on every prefix of a two-node ring with distinct identifiers,
at most one identifier can fail to initiate a send. -/
theorem one_or_other_initiates
    (singletonLive : ∀ id, ∃ r : Path (Config (Fin 1) State Message) (Act (Fin 1) Message Private),
      r.IsExecution (network P ringTarget (singletonID id)) ∧ StopFree r ∧
        ∃ k t, r.events.get? k = some (.respond 0 (),t))
    (pairSafe : ∀ {uid : Fin 2 → Nat}, Function.Injective uid →
      ∀ {s t a}, (network P ringTarget uid).initial s →
      Execution (network P ringTarget uid) s a t →
      (∀ i, .stop i ∉ a) →
      ∀ i j, (.respond i () : Act (Fin 2) Message Private) ∈ a →
        (.respond j () : Act (Fin 2) Message Private) ∈ a → i = j)
    {x y : Nat} (distinct : x ≠ y) :
    LineCost P (singletonID x) 1 ∨ LineCost P (singletonID y) 1 := by
  classical
  by_contra! neither
  obtain ⟨r,runR,stopR,outR⟩ := singletonLive x
  obtain ⟨u,runU,stopU,outU⟩ := singletonLive y
  obtain ⟨_,_,a,startA,execA,quietA,announceA⟩ := silent_announcement runR stopR neither.1 outR
  obtain ⟨_,_,b,startB,execB,quietB,announceB⟩ := silent_announcement runU stopU neither.2 outU
  obtain ⟨_,_,start,exec,_⟩ := close_two_lines startA startB execA execB quietA quietB
  have l : (.respond (0 : Fin 2) () : Act (Fin 2) Message Private) ∈
      a.map (mapAction (Fin.castAdd 1)) ++ b.map (mapAction (Fin.natAdd 1)) :=
    List.mem_append.2 (.inl (List.mem_map.mpr ⟨.respond 0 (),announceA,rfl⟩))
  have r : (.respond (1 : Fin 2) () : Act (Fin 2) Message Private) ∈
      a.map (mapAction (Fin.castAdd 1)) ++ b.map (mapAction (Fin.natAdd 1)) :=
    List.mem_append.2 (.inr (List.mem_map.mpr ⟨.respond 0 (),announceB,rfl⟩))
  have uniqueIDs : Function.Injective (joinedIDs (singletonID x) (singletonID y)) := by
    intro i j eq
    have indices (i : Fin 2) : i = 0 ∨ i = 1 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.le_of_lt_succ i.isLt) with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases indices i with rfl | rfl <;> rcases indices j with rfl | rfl
    · rfl
    · exact (distinct eq).elim
    · exact (distinct eq.symm).elim
    · rfl
  have preserve {Size : Nat} (f : Fin Size → Fin 2) {acts : List (Act (Fin Size) Message Private)}
      (quiet : ∀ a ∈ acts, boundaryQuiet insideLine a) (i : Fin 2) :
      .stop i ∉ acts.map (mapAction f) := by
    intro member
    obtain ⟨a,inList,eq⟩ := List.mem_map.mp member
    have allowed := quiet a inList
    cases a <;> cases eq
    exact allowed
  have noStops (i : Fin 2) : .stop i ∉
      a.map (mapAction (Fin.castAdd 1)) ++ b.map (mapAction (Fin.natAdd 1)) := by
    intro member
    rcases List.mem_append.1 member with left | right
    · exact preserve _ quietA i left
    · exact preserve _ quietB i right
  exact (by decide : (0 : Fin 2) ≠ 1) (pairSafe uniqueIDs start exec noStops 0 1 l r)

private theorem stop_input {n : Nat} [NeZero n] (uid : Fin n → Nat) (i : Fin n) :
    (network P ringTarget uid).role (.stop i) = .input := by
  classical
  let components := PointToPoint.family (endpoints P ringTarget uid)
  change familyRole components (.stop i) = .input
  have roles (c : PointToPoint.Component (Fin n) (Edge (Fin n))) :
      (components c).role (.stop i) = if c = .inl i then .input else .absent := by
    cases c with
    | inl j =>
      change PointToPoint.role (topology ringTarget) (.inl j) (.stop i) = _
      by_cases h : i = j <;> simp [PointToPoint.role,PointToPoint.control,PointToPoint.listener,h,eq_comm]
    | inr e => rfl
  have out : ¬ ∃ c, (components c).role (.stop i) = .output := by
    rintro ⟨c,eq⟩
    rw [roles] at eq
    split at eq <;> cases eq
  have priv : ¬ ∃ c, (components c).role (.stop i) = .internal := by
    rintro ⟨c,eq⟩
    rw [roles] at eq
    split at eq <;> cases eq
  have inp : ∃ c, (components c).role (.stop i) = .input :=
    ⟨.inl i,by simp [roles]⟩
  simp [familyRole,out,priv,inp]

theorem no_stops_without_inputs {n : Nat} [NeZero n] (uid : Fin n → Nat)
    {r : Path (Config (Fin n) State Message) (Act (Fin n) Message Private)}
    (inputs : r.inputs (network P ringTarget uid) = Word.ofList []) : StopFree r := by
  let A := network P ringTarget uid
  intro k i t stopped
  let label := fun e : Act (Fin n) Message Private × Config (Fin n) State Message => some e.1
  let index := r.events.count label k
  have action : r.actions.get? index = some (.stop i) := by
    exact Word.filterMap_at_count r.events label (n := k) (by simp [stopped,label])
  let keep := Option.guard (inputRole A)
  have kept : (r.actions.get? index).bind keep = some (.stop i) := by
    simp [action,keep,Option.guard,inputRole,A,stop_input]
  have hit := Word.filterMap_at_count r.actions keep kept
  change (r.inputs (network P ringTarget uid)).get? _ = _ at hit
  rw [inputs] at hit
  simp [Word.ofList] at hit

/-- The generic I/O automaton scheduler gives a failure-free fair run from
an initial state. A stop would appear in its empty external input word. -/
theorem exists_stop_free_fair {n : Nat} [NeZero n] (uid : Fin n → Nat)
    (partition : TaskPartition (network P ringTarget uid)) :
    ∃ r : Path (Config (Fin n) State Message) (Act (Fin n) Message Private),
      r.IsFairExecution partition ∧ StopFree r := by
  let A := network P ringTarget uid
  obtain ⟨s,init⟩ := A.initialized
  obtain ⟨r,initial,legal,fair,inputs⟩ := FairExtension.exists_suffix partition (Word.ofList []) s
    (fun i _ hit => by simp [Word.ofList] at hit)
  exact ⟨r,⟨⟨initial ▸ init,legal⟩,fair⟩,no_stops_without_inputs uid inputs⟩

/-- Extend a stop-free finite execution fairly without changing its event
indices, intermediate states, or action multiplicities. -/
theorem fair_join_stop_free {n : Nat} [NeZero n] (uid : Fin n → Nat)
    (partition : TaskPartition (network P ringTarget uid))
    {s t : Config (Fin n) State Message} {actions : List (Act (Fin n) Message Private)}
    (initial : (network P ringTarget uid).initial s)
    (prefixRun : Execution (network P ringTarget uid) s actions t)
    (noStops : ∀ i, .stop i ∉ actions) :
    ∃ xs suffix r,
      xs.map Prod.fst = actions ∧
      Path.FairJoin partition (Path.ofList s xs) xs suffix r ∧ StopFree r := by
  obtain ⟨xs,labels,legal,_⟩ := prefixRun.exists_path
  obtain ⟨suffix,r,join,inputs⟩ := fair_execution_extension partition
    (r := Path.ofList s xs) ⟨initial,legal⟩ (xs := xs) rfl
  have quietSuffix := no_stops_without_inputs uid inputs
  refine ⟨xs,suffix,r,labels,join,?_⟩
  intro j i u stopped
  rw [join.path_eq] at stopped
  change (Word.prepend xs suffix.events).get? j = some (.stop i,u) at stopped
  by_cases bound : j < xs.length
  · rw [Word.prepend_get?_lt _ _ bound] at stopped
    exact noStops i (labels ▸ List.mem_map.mpr
      ⟨(.stop i,u),List.mem_iff_getElem?.2 ⟨j,stopped⟩,rfl⟩)
  · have split : j = xs.length + (j - xs.length) := by omega
    rw [split,Word.prepend_get?_add] at stopped
    exact quietSuffix _ i u stopped

/-- Every initialized stop-free finite execution embeds into a failure-free
fair execution with all the original action occurrences retained. -/
theorem extend_stop_free_fair {n : Nat} [NeZero n] (uid : Fin n → Nat)
    (partition : TaskPartition (network P ringTarget uid))
    {s t : Config (Fin n) State Message} {actions : List (Act (Fin n) Message Private)}
    (initial : (network P ringTarget uid).initial s)
    (prefixRun : Execution (network P ringTarget uid) s actions t)
    (noStops : ∀ i, .stop i ∉ actions) :
    ∃ r : Path (Config (Fin n) State Message) (Act (Fin n) Message Private),
      r.IsFairExecution partition ∧ StopFree r ∧
        ∀ a ∈ actions, ∃ i u, r.events.get? i = some (a,u) := by
  obtain ⟨xs,suffix,r,labels,join,quiet⟩ := fair_join_stop_free uid partition initial prefixRun noStops
  refine ⟨r,join.execution,quiet,?_⟩
  intro a member
  rw [← labels] at member
  obtain ⟨⟨_,u⟩,inList,rfl⟩ := List.mem_map.mp member
  obtain ⟨j,pos⟩ := List.mem_iff_getElem?.1 inList
  have bound := (List.getElem?_eq_some_iff.mp pos).1
  refine ⟨j,u,?_⟩
  rw [join.path_eq]
  exact (Word.prepend_get?_lt xs suffix.events bound).trans pos


/-- With only fair-run safety and liveness, the finite-prefix collision still
forces at least one of every two distinct identifiers to initiate. -/
theorem initiates_from_fair_election
    (tasks : ∀ {n : Nat} [NeZero n] (uid : Fin n → Nat), TaskPartition (network P ringTarget uid))
    (live : ∀ id r, r.IsFairExecution (tasks (singletonID id)) → StopFree r →
      ∃ k t, r.events.get? k = some (.respond 0 (),t))
    (safe : ∀ (uid : Fin 2 → Nat), Function.Injective uid →
      ∀ r, r.IsFairExecution (tasks uid) → StopFree r →
      ∀ k l i j s t, r.events.get? k = some (.respond i (),s) →
        r.events.get? l = some (.respond j (),t) → i = j)
    {x y : Nat} (different : x ≠ y) :
    LineCost P (singletonID x) 1 ∨ LineCost P (singletonID y) 1 := by
  apply one_or_other_initiates _ _ different
  · intro id
    obtain ⟨r,fair,stopFree⟩ := exists_stop_free_fair (singletonID id) (tasks (singletonID id))
    exact ⟨r,fair.1,stopFree,live id r fair stopFree⟩
  · intro uid uidDistinct s t a initial run stopFree i j outI outJ
    obtain ⟨r,fair,noStops,retained⟩ := extend_stop_free_fair uid (tasks uid) initial run stopFree
    obtain ⟨k,u,eventI⟩ := retained _ outI
    obtain ⟨l,v,eventJ⟩ := retained _ outJ
    exact safe uid uidDistinct r fair noStops k l i j u v eventI eventJ

end DistributedAlgorithms.Burns
