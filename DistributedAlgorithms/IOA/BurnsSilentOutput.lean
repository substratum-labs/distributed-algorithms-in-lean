import DistributedAlgorithms.IOA.BurnsInitiator
import DistributedAlgorithms.IOA.FairExtension
import Mathlib.Logic.Relation

namespace DistributedAlgorithms.Burns

open IOA
open HS (Side)
open PointToPoint (Component)
open Relation (ReflTransGen)

variable {State Message Private : Type}

inductive QuietLocal (P : Protocol State Message Private) : State → State → Prop
  | internal {s t : State} (event : Private) : P.internal s event t → QuietLocal P s t
  | announce {s t : State} : P.announce s t → QuietLocal P s t

def CanSendLocally (P : Protocol State Message Private) (s : State) : Prop :=
  ∃ t d payload u, ReflTransGen (QuietLocal P) s t ∧ P.send t d payload u

def CanAnnounceLocally (P : Protocol State Message Private) (s : State) : Prop :=
  ∃ t u, ReflTransGen (QuietLocal P) s t ∧ P.announce t u

section Network

variable {Node : Type} [DecidableEq Node]
variable {P : Protocol State Message Private} {target : Edge Node → Node} {uid : Node → Nat}

private def setNode (s : Config Node State Message) (i : Node) (next : State) :
    Config Node State Message
  | .inl j => if j = i then next else node s j
  | .inr e => queue s e

private def setQueue (s : Config Node State Message) (edge : Edge Node) (data : List Message) :
    Config Node State Message
  | .inl i => node s i
  | .inr e => if e = edge then data else queue s e

private def ProcessLocal (a : Act Node Message Private) (i : Node) : Prop :=
  (∃ event, a = .internal i event) ∨ a = .respond i ()

private theorem send_role {i j : Node} (d : Side) (msg : Message) :
    (PointToPoint.family (endpoints P target uid) (.inl j)).role (.send (i,d) msg) =
      if j = i then .output else .absent := by
  rw [PointToPoint.family_role]
  by_cases here : j = i
  · subst j
    simp [PointToPoint.role,PointToPoint.control,topology]
  · simp [PointToPoint.role,PointToPoint.control,PointToPoint.listener,topology,here,Ne.symm here]

private theorem quiet_role {a : Act Node Message Private} {i : Node} (locality : ProcessLocal a i) :
    (∀ j, j ≠ i → (PointToPoint.family (endpoints P target uid) (.inl j)).role a = .absent) ∧
      (∀ e, (PointToPoint.family (endpoints P target uid) (.inr e)).role a = .absent) ∧
      (PointToPoint.family (endpoints P target uid) (.inl i)).role a ≠ .absent := by
  rcases locality with ⟨event,rfl⟩ | rfl <;>
    simp [PointToPoint.family_role,PointToPoint.role,PointToPoint.control,PointToPoint.listener,eq_comm]

private theorem quiet_step {s : Config Node State Message} {i : Node} {next : State}
    {a : Act Node Message Private} (locality : ProcessLocal a i)
    (move : localStep P target i (node s i) a next) :
    (network P target uid).step s a (setNode s i next) := by
  have ⟨other,queues,present⟩ := quiet_role (P := P) (target := target) (uid := uid) locality
  refine ⟨fun absent => present ((familyRole_absent_iff _ _).1 absent (.inl i)),?_⟩
  intro c
  cases c with
  | inl j =>
    by_cases same : j = i
    · subst j
      simp only [Participates,ite_eq_right present]
      change localStep P target i (node s i) a (if i = i then next else node s i)
      simpa using move
    · simp [Participates,other j same,setNode,same]
  | inr e => simp [Participates,queues e,setNode]

private theorem send_step {s : Config Node State Message} {i : Node} {d : Side}
    {msg : Message} {next : State} (send : P.send (node s i) d msg next) :
    ∃ t, (network P target uid).step s (.send (i,d) msg) t := by
  let t := setQueue (setNode s i next) (i,d) (queue s (i,d) ++ [msg])
  refine ⟨t,⟨?_,?_⟩⟩
  · intro absent
    have atNode := (familyRole_absent_iff _ _).1 absent (.inl i)
    simp [send_role] at atNode
  · intro c
    cases c with
    | inl j =>
      rw [Participates,send_role]
      by_cases same : j = i
      · subst j
        simp only [↓reduceIte, reduceCtorEq]
        change i = i ∧ P.send (node s i) d msg (if i = i then next else node s i)
        exact ⟨rfl,by simpa using send⟩
      · simp [same,t,setQueue,setNode]
    | inr e =>
      rw [Participates,PointToPoint.family_role]
      by_cases same : e = (i,d)
      · subst e
        have link : (PointToPoint.fifo (i,d)).step (queue s (i,d))
            (.send (i,d) msg : Act Node Message Private) (queue t (i,d)) := by
          refine ⟨(.send,msg),by simp [PointToPoint.port],?_⟩
          change queue t (i,d) = queue s (i,d) ++ [msg]
          simp [queue,t,setQueue]
        simp [PointToPoint.role,PointToPoint.control,PointToPoint.listener,topology]
        exact link
      · simp [PointToPoint.role,PointToPoint.control,PointToPoint.listener,topology,t,setQueue,setNode,
          same,Ne.symm same]

private theorem receive_requires_packet {s t : Config Node State Message}
    {e : Edge Node} {msg : Message} (step : (network P target uid).step s (.receive e msg) t) :
    queue s e ≠ [] := by
  have link := step.2 (.inr e)
  have out : (PointToPoint.family (endpoints P target uid) (.inr e)).role
        (.receive e msg) = .output := by
    rw [PointToPoint.family_role]
    simp [PointToPoint.role,PointToPoint.control]
  simp only [Participates,out,reduceCtorEq,↓reduceIte] at link
  obtain ⟨port,decode,drive⟩ := link
  have decode' : some (.receive,msg) = some port := by
    simpa [PointToPoint.port] using decode
  obtain rfl := Option.some.inj decode'
  have eq := ReliableFIFO.step_receive drive
  change queue s e = msg :: queue t e at eq
  exact fun empty => by rw [empty] at eq; cases eq

private theorem stationary_queues_of_quiet {s t : Config Node State Message}
    {a : Act Node Message Private} {i : Node} (locality : ProcessLocal a i)
    (move : (network P target uid).step s a t) : ∀ e, queue t e = queue s e := by
  intro e
  have part := move.2 (.inr e)
  rw [Participates,(quiet_role (P := P) (target := target) (uid := uid) locality).2.1 e] at part
  exact part

private theorem project_quiet_step {s t : Config Node State Message}
    {a : Act Node Message Private} {i : Node} (locality : ProcessLocal a i)
    (move : (network P target uid).step s a t) :
    QuietLocal P (node s i) (node t i) ∧ ∀ j, j ≠ i → node t j = node s j := by
  obtain ⟨outside,_,present⟩ := quiet_role (P := P) (target := target) (uid := uid) locality
  have on := move.2 (.inl i)
  simp only [Participates,ite_eq_right present] at on
  refine ⟨?_,?_⟩
  · rcases locality with ⟨event,rfl⟩ | rfl
    · have p : i = i ∧ P.internal (node s i) event (node t i) := on
      exact .internal event p.2
    · have p : i = i ∧ P.announce (node s i) (node t i) := on
      exact .announce p.2
  · intro j ne
    have off := move.2 (.inl j)
    rw [Participates,outside j ne] at off
    exact off

private theorem project_send_step {s t : Config Node State Message} {i : Node} {d : Side}
    {msg : Message} (move : (network P target uid).step s (.send (i,d) msg) t) :
    P.send (node s i) d msg (node t i) := by
  have on := move.2 (.inl i)
  rw [Participates,send_role] at on
  simp only [↓reduceIte, reduceCtorEq] at on
  change i = i ∧ P.send (node s i) d msg (node t i) at on
  exact on.2

private theorem append_local_fragment {S Act : Type} {A : Automaton S Act} {s t u : S}
    {a b : List Act} (front : Execution A s a t) (back : Execution A t b u) :
    Execution A s (a ++ b) u := by
  induction front with
  | nil => exact back
  | cons step _ ih => exact .cons step (ih back)

/-- The internal and announcement steps of a single process can run on
any network containing it, without changing any other process or queue. -/
theorem realize_quiet_local {s : Config Node State Message} {i : Node} {next : State}
    (path : ReflTransGen (QuietLocal P) (node s i) next) :
    ∃ a, Execution (network P target uid) s a (setNode s i next) ∧
      ∀ e ∈ a, ProcessLocal e i := by
  induction path with
  | refl =>
    have same : setNode s i (node s i) = s := by
      funext c
      cases c with
      | inr e => rfl
      | inl j =>
        by_cases here : j = i
        · subst j
          simp [setNode,node]
        · simp [setNode,node,here]
    refine ⟨[],?_,by simp⟩
    rw [same]
    exact .nil s
  | @tail middle last _ move ih =>
    obtain ⟨trace,run,quiet⟩ := ih
    let mid := setNode s i middle
    have atNode : node mid i = middle := by simp [mid,setNode,node]
    have finish : setNode mid i last = setNode s i last := by
      funext c
      cases c with
      | inr e => rfl
      | inl j => by_cases here : j = i <;> simp [setNode,node,mid,here]; rfl
    have extend (e : Act Node Message Private) (locality : ProcessLocal e i)
        (step : localStep P target i middle e last) :
        ∃ a, Execution (network P target uid) s a (setNode s i last) ∧
          ∀ e ∈ a, ProcessLocal e i := by
      have real := quiet_step (uid := uid) (s := mid) locality (atNode.symm ▸ step)
      have movePath : Execution (network P target uid) mid [e] (setNode s i last) :=
        finish ▸ .cons real (.nil _)
      refine ⟨trace ++ [e],append_local_fragment run movePath,?_⟩
      intro a h
      rcases List.mem_append.1 h with earlier | atEnd
      · exact quiet a earlier
      · exact (List.mem_singleton.mp atEnd).symm ▸ locality
    cases move with
    | internal event step => exact extend (.internal i event) (Or.inl ⟨event,rfl⟩) ⟨rfl,step⟩
    | announce step => exact extend (.respond i ()) (Or.inr rfl) ⟨rfl,step⟩

/-- An endpoint whose host open line admits no more sends cannot send
after a finite sequence of its own autonomous actions. The test replays
the local sequence and the hypothetical send on that same host. -/
theorem local_blocked_by_open_saturation {s : Config Node State Message} {i : Node}
    {inside : Edge Node → Prop}
    (noMore : ∀ {t trace}, Execution (network P target uid) s trace t →
      (∀ a ∈ trace, boundaryQuiet inside a) → sends trace = 0) :
    ¬ CanSendLocally P (node s i) := by
  rintro ⟨next,d,msg,last,path,move⟩
  obtain ⟨a,exec,locality⟩ := realize_quiet_local (target := target) (uid := uid) path
  have atNode : node (setNode s i next) i = next := by simp [node,setNode]
  obtain ⟨t,step⟩ := send_step (target := target) (uid := uid) (atNode.symm ▸ move)
  have run : Execution (network P target uid) s (a ++ [.send (i,d) msg]) t :=
    append_local_fragment exec (.cons step (.nil t))
  have noSend := noMore run (by
    intro act member
    rcases List.mem_append.1 member with prior | final
    · rcases locality act prior with ⟨_,rfl⟩ | rfl <;> trivial
    · obtain rfl := List.mem_singleton.mp final
      trivial)
  rw [sends_append] at noSend
  change sends a + 1 = 0 at noSend
  omega

def NoStopsIn {Node : Type} (trace : List (Act Node Message Private)) : Prop :=
  ∀ i, .stop i ∉ trace

private theorem step_quiet_of_blocked {s t : Config Node State Message}
    {a : Act Node Message Private} (move : (network P target uid).step s a t)
    (empty : ∀ e, queue s e = []) (blocked : ∀ i, ¬ CanSendLocally P (node s i))
    (noStop : ∀ i, a ≠ .stop i) :
    ∃ i, ProcessLocal a i := by
  cases a with
  | stop i => exact (noStop i rfl).elim
  | invoke _ x => exact x.elim
  | send e msg =>
    obtain ⟨i,d⟩ := e
    exact (blocked i ⟨_,d,msg,_,.refl,project_send_step move⟩).elim
  | receive e msg => exact (receive_requires_packet move (empty e)).elim
  | internal i event => exact ⟨i,Or.inl ⟨event,rfl⟩⟩
  | respond i y => exact ⟨i,Or.inr (by cases y; rfl)⟩

/-- Empty queues and endpoint-local inability to start a send are
preserved by any failure-free fragment. Every announcement in it was
already locally possible at its start. -/
theorem autonomous_execution {s t : Config Node State Message}
    {trace : List (Act Node Message Private)} (run : Execution (network P target uid) s trace t)
    (empty : ∀ e, queue s e = []) (blocked : ∀ i, ¬ CanSendLocally P (node s i))
    (stops : NoStopsIn trace) :
    (∀ e, queue t e = []) ∧ (∀ i, ¬ CanSendLocally P (node t i)) ∧
      (∀ a ∈ trace, ∃ i, ProcessLocal a i) ∧
      (∀ i, .respond i () ∈ trace → CanAnnounceLocally P (node s i)) := by
  classical
  induction run with
  | nil => exact ⟨empty,blocked,by simp,by simp⟩
  | @cons s u t a rest move _ ih =>
    obtain ⟨i,happened⟩ := step_quiet_of_blocked move empty blocked
      (fun i eq => stops i (eq ▸ List.mem_cons_self))
    obtain ⟨localMove,others⟩ := project_quiet_step happened move
    have advance (j : Node) : ReflTransGen (QuietLocal P) (node s j) (node u j) := by
      by_cases eq : j = i
      · subst j
        exact .single localMove
      · rw [others j eq]
    have emptyU : ∀ e, queue u e = [] :=
      fun e => (stationary_queues_of_quiet happened move e).trans (empty e)
    have blockedU : ∀ j, ¬ CanSendLocally P (node u j) := by
      intro j send
      obtain ⟨v,d,m,w,path,transition⟩ := send
      exact blocked j ⟨v,d,m,w,(advance j).trans path,transition⟩
    obtain ⟨emptyT,blockedT,quietT,leaderT⟩ :=
      ih emptyU blockedU (fun i m => stops i (List.mem_cons_of_mem _ m))
    refine ⟨emptyT,blockedT,?_,?_⟩
    · intro act member
      rcases List.mem_cons.1 member with rfl | later
      · exact ⟨i,happened⟩
      · exact quietT act later
    · intro j event
      rcases List.mem_cons.1 event with first | later
      · subst a
        have owner : j = i := by
          rcases happened with ⟨_,different⟩ | same
          · cases different
          · cases same
            rfl
        subst j
        have actual := move.2 (.inl i)
        have present := (quiet_role (P := P) (target := target) (uid := uid) happened).2.2
        simp only [Participates,ite_eq_right present] at actual
        have response : i = i ∧ P.announce (node s i) (node u i) := actual
        exact ⟨_,_,.refl,response.2⟩
      · obtain ⟨v,w,path,response⟩ := leaderT j later
        exact ⟨v,w,(advance j).trans path,response⟩

/-- A possible local announcement can be inserted into a finite
execution on any network with this endpoint state. -/
theorem realize_local_announcement {s : Config Node State Message} {i : Node}
    (announce : CanAnnounceLocally P (node s i)) :
    ∃ t a, Execution (network P target uid) s a t ∧ (∀ e ∈ a, ProcessLocal e i) ∧
      .respond i () ∈ a ∧ ∀ j, j ≠ i → node t j = node s j := by
  obtain ⟨v,w,path,response⟩ := announce
  obtain ⟨a,exec,locality⟩ := realize_quiet_local (target := target) (uid := uid) path
  let mid := setNode s i v
  have atNode : node mid i = v := by simp [node,mid,setNode]
  have step := quiet_step (target := target) (uid := uid) (s := mid) (Or.inr rfl : ProcessLocal (.respond i ()) i)
    (show i = i ∧ P.announce (node mid i) w from ⟨rfl,atNode.symm ▸ response⟩)
  let t := setNode mid i w
  refine ⟨t,a ++ [.respond i ()],append_local_fragment exec (.cons step (.nil t)),?_,
    List.mem_append.2 (Or.inr List.mem_cons_self),?_⟩
  · intro e member
    rcases List.mem_append.1 member with earlier | final
    · exact locality e earlier
    · obtain rfl := List.mem_singleton.mp final
      exact Or.inr rfl
  · intro j other
    simp [node,t,mid,setNode,other]
    rfl

theorem no_sends_after_recombination {s t : Config Node State Message}
    {trace : List (Act Node Message Private)} (run : Execution (network P target uid) s trace t)
    (empty : ∀ e, queue s e = []) (blocked : ∀ i, ¬ CanSendLocally P (node s i))
    (stops : NoStopsIn trace) : sends trace = 0 := by
  have quiet := (autonomous_execution run empty blocked stops).2.2.1
  by_contra nonzero
  obtain ⟨a,member,sent⟩ := List.countP_pos_iff.mp (Nat.pos_of_ne_zero nonzero)
  obtain ⟨i,⟨event,rfl⟩ | rfl⟩ := quiet a member <;> cases sent

end Network

section FairElection

variable {P : Protocol State Message Private} {n : Nat} [NeZero n] {uid : Fin n → Nat}

def Candidate (P : Protocol State Message Private) (s : Config (Fin n) State Message)
    (trace : List (Act (Fin n) Message Private)) (i : Fin n) : Prop :=
  .respond i () ∈ trace ∨ CanAnnounceLocally P (node s i)

omit [NeZero n] in
private theorem quiet_no_stops {trace : List (Act (Fin n) Message Private)} {i : Fin n}
    (quiet : ∀ a ∈ trace, ProcessLocal a i) : NoStopsIn trace := by
  intro j stop
  rcases quiet (.stop j) stop with ⟨_,different⟩ | different <;> cases different

omit [NeZero n] in
/-- Transport a candidate by preserving its own state and any recorded
announcement, including when the candidate is an unmoved interior node. -/
theorem transfer_candidate {m : Nat} {left : Config (Fin m) State Message}
    {right : Config (Fin n) State Message}
    {a : List (Act (Fin m) Message Private)} {b : List (Act (Fin n) Message Private)}
    {i : Fin m} {j : Fin n} (candidate : Candidate P left a i)
    (history : .respond i () ∈ a → .respond j () ∈ b)
    (state : node left i = node right j) :
    Candidate P right b j := by
  rcases candidate with present | possible
  · exact Or.inl (history present)
  · exact Or.inr (state ▸ possible)

private theorem realize_candidate {uid : Fin n → Nat} {s base : Config (Fin n) State Message}
    {prefixTrace : List (Act (Fin n) Message Private)} {i : Fin n}
    (run : Execution (network P ringTarget uid) s prefixTrace base)
    (stops : NoStopsIn prefixTrace) (candidate : Candidate P base prefixTrace i) :
    ∃ t a, Execution (network P ringTarget uid) s (prefixTrace ++ a) t ∧
      NoStopsIn (prefixTrace ++ a) ∧ .respond i () ∈ prefixTrace ++ a ∧
      ∀ j, j ≠ i → node t j = node base j := by
  rcases candidate with present | possible
  · exact ⟨base,[],by simpa using run,by simpa using stops,by simpa using present,fun _ _ => rfl⟩
  · obtain ⟨t,a,extra,quiet,event,other⟩ :=
      realize_local_announcement (target := ringTarget) (uid := uid) possible
    refine ⟨t,a,append_local_fragment run extra,?_,List.mem_append.2 (Or.inr event),other⟩
    intro j hit
    exact (List.mem_append.1 hit).elim (stops j) (quiet_no_stops quiet j)

private theorem has_candidate {s base : Config (Fin n) State Message}
    {prefixTrace : List (Act (Fin n) Message Private)}
    (partition : TaskPartition (network P ringTarget uid))
    (live : ∀ r, r.IsFairExecution partition → StopFree r →
      ∃ i k u, r.events.get? k = some (.respond i (),u))
    (initial : (network P ringTarget uid).initial s)
    (run : Execution (network P ringTarget uid) s prefixTrace base) (stops : NoStopsIn prefixTrace)
    (empty : ∀ e, queue base e = []) (blocked : ∀ i, ¬ CanSendLocally P (node base i)) :
    ∃ i, Candidate P base prefixTrace i := by
  obtain ⟨xs,labels,legal,last⟩ := run.exists_path
  obtain ⟨suffix,r,join,inputs⟩ := fair_execution_extension partition
    (r := Path.ofList s xs) ⟨initial,legal⟩ (xs := xs) rfl
  have noStopsSuffix := no_stops_without_inputs uid inputs
  have stopFree : StopFree r := by
    intro k j u hit
    rw [join.path_eq] at hit
    change (Word.prepend xs suffix.events).get? k = some (.stop j,u) at hit
    by_cases before : k < xs.length
    · rw [Word.prepend_get?_lt _ _ before] at hit
      apply stops j
      rw [← labels]
      exact List.mem_map.mpr ⟨_,List.mem_iff_getElem?.mpr ⟨k,hit⟩,rfl⟩
    · have split : k = xs.length + (k-xs.length) := by omega
      rw [split,Word.prepend_get?_add] at hit
      exact noStopsSuffix _ j u hit
  obtain ⟨i,k,u,announced⟩ := live r join.execution stopFree
  refine ⟨i,?_⟩
  rw [join.path_eq] at announced
  change (Word.prepend xs suffix.events).get? k = some (.respond i (),u) at announced
  by_cases before : k < xs.length
  · left
    rw [Word.prepend_get?_lt _ _ before] at announced
    rw [← labels]
    exact List.mem_map.mpr ⟨_,List.mem_iff_getElem?.mpr ⟨k,announced⟩,rfl⟩
  · right
    have split : k = xs.length + (k-xs.length) := by omega
    rw [split,Word.prepend_get?_add] at announced
    have atBase : suffix.start = base := join.suffix_start.trans last
    obtain ⟨t,slice⟩ := execution_cut_of_legal join.suffix_legal (k-xs.length+1)
    rw [atBase] at slice
    have noStops : NoStopsIn ((suffix.events.finiteCut (k-xs.length+1)).map Prod.fst) := by
      intro j member
      obtain ⟨l,_,v,hit⟩ := cut_member_iff.mp member
      exact noStopsSuffix l j v hit
    exact (autonomous_execution slice empty blocked noStops).2.2.2 i
      (cut_member_iff.mpr ⟨_,Nat.lt_succ_self _,u,announced⟩)

theorem candidates_same_process {s base : Config (Fin n) State Message}
    {prefixTrace : List (Act (Fin n) Message Private)}
    (partition : TaskPartition (network P ringTarget uid))
    (safe : ∀ r, r.IsFairExecution partition → StopFree r →
      ∀ i j k l u v, r.events.get? k = some (.respond i (),u) →
        r.events.get? l = some (.respond j (),v) → i = j)
    (initial : (network P ringTarget uid).initial s)
    (run : Execution (network P ringTarget uid) s prefixTrace base) (stops : NoStopsIn prefixTrace)
    {i j : Fin n} (first : Candidate P base prefixTrace i) (second : Candidate P base prefixTrace j) :
    i = j := by
  by_contra different
  obtain ⟨mid,a,prefixA,stopA,eventA,untouched⟩ := realize_candidate run stops first
  have secondA : Candidate P mid (prefixTrace ++ a) j := by
    rcases second with present | possible
    · exact Or.inl (List.mem_append.2 (Or.inl present))
    · right
      rw [untouched j (Ne.symm different)]
      exact possible
  obtain ⟨t,b,prefixB,stopB,eventB,_⟩ := realize_candidate prefixA stopA secondA
  obtain ⟨r,fair,stopFree,retained⟩ := extend_stop_free_fair uid partition initial prefixB stopB
  obtain ⟨k,u,hitA⟩ := retained (.respond i ()) (List.mem_append.2 (Or.inl eventA))
  obtain ⟨l,v,hitB⟩ := retained (.respond j ()) eventB
  exact different (safe r fair stopFree i j k l u v hitA hitB)

/-- At a recombined state with empty queues and locally blocked endpoints,
the set of candidates determined by the past and by autonomous future
announcements has exactly one process in a correct ring. Fairness is
used through a genuine stop-free extension of the given prefix. -/
theorem unique_candidate_after_recombination {s base : Config (Fin n) State Message}
    {prefixTrace : List (Act (Fin n) Message Private)}
    (partition : TaskPartition (network P ringTarget uid))
    (live : ∀ r, r.IsFairExecution partition → StopFree r →
      ∃ i k u, r.events.get? k = some (.respond i (),u))
    (safe : ∀ r, r.IsFairExecution partition → StopFree r →
      ∀ i j k l u v, r.events.get? k = some (.respond i (),u) →
        r.events.get? l = some (.respond j (),v) → i = j)
    (initial : (network P ringTarget uid).initial s)
    (run : Execution (network P ringTarget uid) s prefixTrace base) (stops : NoStopsIn prefixTrace)
    (empty : ∀ e, queue base e = []) (blocked : ∀ i, ¬ CanSendLocally P (node base i)) :
    ∃! i, Candidate P base prefixTrace i := by
  obtain ⟨i,present⟩ := has_candidate partition live initial run stops empty blocked
  exact ⟨i,present,fun _ other => candidates_same_process partition safe initial run stops other present⟩

end FairElection

end DistributedAlgorithms.Burns
