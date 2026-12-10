import DistributedAlgorithms.IOA.AsyncPetersonModel
import DistributedAlgorithms.IOA.TaskDeadlines
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! Occurrence-level FIFO histories and local stream evaluation for Peterson. -/
namespace DistributedAlgorithms.AsyncPeterson

open IOA DistributedAlgorithms.Ring

variable {n : Nat} [NeZero n] {uid : Fin n → Nat}

/-- The local internal action is determined by the comparison stage. It may
wait until the incoming queue is nonempty. -/
def nextControl (s : Local) : Control :=
  match s.stage with
  | .first _ => .first
  | .second _ _ => .second
  | .compare own middle other => if max own other < middle then .advance else .retire
  | .relay => .relay

/-- Evaluate the endpoint with a complete reference input already available.
Its outgoing list is a production history and is never dequeued. -/
def referenceFrame (own : Nat) (input : List Nat) : Nat → Local
  | 0 => {initial own with incoming := input}
  | k+1 =>
    let s := referenceFrame own input k
    (perform s (nextControl s)).getD s

private theorem perform_output_prefix {s t : Local} {c : Control}
    (performed : perform s c = some t) : s.outgoing <+: t.outgoing := by
  cases c <;> cases mode : s.stage <;> cases input : s.incoming <;>
    simp [perform,mode,input] at performed
  all_goals
    first | (subst t; first | exact ⟨_,rfl⟩ | exact ⟨[],by simp⟩) |
      (obtain ⟨_,rfl⟩ := performed; first | exact ⟨_,rfl⟩ | exact ⟨[],by simp⟩)

/-- The local evaluator only appends to its output stream. -/
theorem reference_output_mono (own : Nat) (input : List Nat) {a b : Nat} (before : a ≤ b) :
    (referenceFrame own input a).outgoing <+: (referenceFrame own input b).outgoing := by
  induction before with
  | refl => exact ⟨[],by simp⟩
  | @step k le prior =>
    let s := referenceFrame own input k
    change (referenceFrame own input a).outgoing <+: ((perform s (nextControl s)).getD s).outgoing
    cases performed : perform s (nextControl s) with
    | none => exact prior
    | some t => exact prior.trans (perform_output_prefix performed)

/-- Once a reference evaluator has no next control step, every later
reference frame is that same terminal state. -/
theorem reference_fixed_after (own : Nat) (input : List Nat) {a b : Nat}
    (fixed : perform (referenceFrame own input a)
      (nextControl (referenceFrame own input a)) = none) (later : a ≤ b) :
    referenceFrame own input b = referenceFrame own input a := by
  induction later with
  | refl => rfl
  | @step k le prior =>
    simp [referenceFrame,prior,fixed]

/-- A finite terminal evaluator gives a simple certificate for all cutoffs. -/
theorem reference_output_of_terminal (own : Nat) (input output : List Nat) (a : Nat)
    (fixed : perform (referenceFrame own input a)
      (nextControl (referenceFrame own input a)) = none)
    (complete : (referenceFrame own input a).outgoing = output) (k : Nat) :
    (referenceFrame own input k).outgoing <+: output := by
  by_cases earlier : k ≤ a
  · rw [← complete]
    exact reference_output_mono own input earlier
  · rw [reference_fixed_after own input fixed (by omega),complete]

/-- The evaluator remembers that a matching first read has occurred. -/
theorem reference_unselected_before (own : Nat) (input : List Nat) {a b : Nat}
    (later : a ≤ b) (unselected : (referenceFrame own input b).status = .searching) :
    (referenceFrame own input a).status = .searching := by
  induction later with
  | refl => exact unselected
  | @step k le previous =>
    apply previous
    let s := referenceFrame own input k
    change ((perform s (nextControl s)).getD s).status = .searching at unselected
    cases action : perform s (nextControl s) with
    | none => simpa [action,s] using unselected
    | some t =>
      have h : t.status = .searching := by simpa [action] using unselected
      rcases control_status action with same | ⟨_,_,_,_,_,_,chosen⟩
      · exact same ▸ h
      · rw [chosen] at h
        contradiction

/-- The reference has produced the real sends plus the pending outgoing FIFO,
and has the real inbox followed by its still-undelivered input. -/
structure FrameAgreement (sent future : List Nat) (s reference : Local) : Prop where
  stage : s.stage = reference.stage
  outgoing : sent ++ s.outgoing = reference.outgoing
  incoming : s.incoming ++ future = reference.incoming
  unselected : (s.status = .searching) ↔ (reference.status = .searching)

/-- Supplying the future input early preserves the result of every actual
internal action. Being elected or already reported has the same effect on
subsequent internal actions. -/
theorem local_replay {sent future : List Nat} {s reference t : Local} {c : Control}
    (agrees : FrameAgreement sent future s reference) (executed : perform s c = some t) :
    c = nextControl reference ∧ ∃ next,
      perform reference c = some next ∧ FrameAgreement sent future t next := by
  obtain ⟨mode,outbox,inbox,searching⟩ := agrees
  cases c with
  | first =>
    cases current : s.stage <;> cases input : s.incoming <;> simp [perform,current,input] at executed
    rename_i own head tail
    subst t
    have refMode : reference.stage = .first own := mode.symm.trans current
    have refInput : reference.incoming = head :: (tail ++ future) := by rw [← inbox,input]; rfl
    let refStatus := if head = own ∧ reference.status = .searching then .chosen else reference.status
    refine ⟨by simp [nextControl,refMode], {reference with
      stage := .second own head
      status := refStatus
      incoming := tail ++ future
      outgoing := reference.outgoing ++ [head]}, ?_, ?_⟩
    · simp [perform,refMode,refInput,refStatus]
    · refine ⟨rfl, ?_, rfl, ?_⟩
      · rw [← outbox, List.append_assoc]
      · by_cases same : head = own
        · by_cases old : s.status = .searching
          · have ref := searching.mp old
            simp [refStatus,same,old,ref]
          · have ref : reference.status ≠ .searching := fun yes => old (searching.mpr yes)
            simp [refStatus,same,old,ref]
        · simpa [refStatus,same] using searching
  | second =>
    cases current : s.stage <;> cases input : s.incoming <;> simp [perform,current,input] at executed
    rename_i own middle head tail
    subst t
    have refMode : reference.stage = .second own middle := mode.symm.trans current
    have refInput : reference.incoming = head :: (tail ++ future) := by rw [← inbox,input]; rfl
    refine ⟨by simp [nextControl,refMode], {reference with
      stage := .compare own middle head
      incoming := tail ++ future}, ?_, ⟨rfl,outbox,rfl,searching⟩⟩
    simp [perform,refMode,refInput]
  | advance =>
    cases current : s.stage <;> simp [perform,current] at executed
    rename_i own middle other
    obtain ⟨⟨largerOwn,largerOther⟩,rfl⟩ := executed
    have refMode : reference.stage = .compare own middle other := mode.symm.trans current
    have wins : max own other < middle := max_lt largerOwn largerOther
    refine ⟨by simp [nextControl,refMode,wins], {reference with
      stage := .first middle
      outgoing := reference.outgoing ++ [middle]}, ?_, ⟨rfl,?_,inbox,searching⟩⟩
    · simp [perform,refMode,wins]
    · rw [← outbox, List.append_assoc]
  | retire =>
    cases current : s.stage <;> simp [perform,current] at executed
    rename_i own middle other
    obtain ⟨loses,rfl⟩ := executed
    have refMode : reference.stage = .compare own middle other := mode.symm.trans current
    have losesMax : middle ≤ max own other := le_max_iff.mpr loses
    refine ⟨by simp [nextControl,refMode,Nat.not_lt.mpr losesMax], {reference with stage := .relay},
      ?_, ⟨rfl,outbox,inbox,searching⟩⟩
    simp [perform,refMode,losesMax]
  | relay =>
    cases current : s.stage <;> cases input : s.incoming <;> simp [perform,current,input] at executed
    rename_i head tail
    subst t
    have refMode : reference.stage = .relay := mode.symm.trans current
    have refInput : reference.incoming = head :: (tail ++ future) := by rw [← inbox,input]; rfl
    refine ⟨by simp [nextControl,refMode], {reference with
      incoming := tail ++ future
      outgoing := reference.outgoing ++ [head]}, ?_, ⟨refMode.symm,?_,rfl,searching⟩⟩
    · simp [perform,refMode,refInput]
    · rw [← outbox, List.append_assoc]

/-- History over an actual finite prefix, selected from the network labels. -/
def history {Payload : Type} (r : Path (Config n) (Act n))
    (select : Act n → Option Payload) : Nat → List Payload
  | 0 => []
  | k+1 => history r select k ++ ((r.events.get? k).bind fun event => select event.1).toList

def sendOn (e : Fin n) : Act n → Option Nat
  | .send d v => if d = e then some v else none
  | _ => none

def receiveOn (e : Fin n) : Act n → Option Nat
  | .receive d v => if d = e then some v else none
  | _ => none

def internalAt (i : Fin n) : Act n → Option Control
  | .internal j c => if j = i then some c else none
  | _ => none

def NoStops (r : Path (Config n) (Act n)) : Prop :=
  ∀ k i t, r.events.get? k ≠ some (.stop i,t)

private theorem performing_preserves_stop {s t : Local} {c : Control}
    (exec : perform s c = some t) : t.stopped = s.stopped := by
  cases c <;> cases phase : s.stage <;> cases inbox : s.incoming <;>
    simp [perform,phase,inbox] at exec
  all_goals first | (subst t; rfl) | (obtain ⟨_,rfl⟩ := exec; rfl)

private theorem step_preserves_stop {s t : Config n} {a : Act n}
    (step : (network uid).step s a t) (i : Fin n) (quiet : a ≠ .stop i) :
    (node t i).stopped = (node s i).stopped := by
  by_cases other : i ≠ affectedNode a
  · rw [other_node step other]
  · have equal : i = affectedNode a := by simpa using other
    subst i
    cases a with
    | invoke _ x => exact x.elim
    | stop i => exact (quiet rfl).elim
    | send i v =>
      obtain ⟨_,_,_,changed⟩ := send_node step
      simp only [affectedNode]
      rw [changed]
    | receive e v =>
      simp only [affectedNode]
      rw [receive_node step]
      split <;> rfl
    | internal i c => exact performing_preserves_stop (internal_node step).2
    | respond i u =>
      cases u
      simp only [affectedNode]
      rw [(respond_node step).2.2]

theorem never_stopped {r : Path (Config n) (Act n)} (run : r.IsExecution (network uid))
    (noStops : NoStops r) (i : Fin n) (k : Nat) : (node (r.stateAt k) i).stopped = false := by
  induction k with
  | zero => exact congrArg Local.stopped (initial_node run.1 i)
  | succ k prior =>
    cases hit : r.events.get? k with
    | none => simpa [Path.stateAt,hit] using prior
    | some event =>
      obtain ⟨a,t⟩ := event
      rw [Path.poststate hit, step_preserves_stop (run.2 _ _ _ hit) i]
      · exact prior
      · intro same
        subst a
        exact noStops k i t hit

/-- A link's delivered prefix followed by its pending FIFO is exactly
the send history of that same link. -/
theorem link_history_balance {r : Path (Config n) (Act n)}
    (run : r.IsExecution (network uid)) (e : Fin n) (k : Nat) :
    history r (receiveOn e) k ++ queue (r.stateAt k) e = history r (sendOn e) k := by
  induction k with
  | zero => simp [history,Path.stateAt,initial_queue run.1]
  | succ k prior =>
    cases hit : r.events.get? k with
    | none => simpa [history,Path.stateAt,hit] using prior
    | some event =>
      obtain ⟨a,t⟩ := event
      rw [Path.poststate hit]
      have move := run.2 k a t hit
      cases a with
      | respond | stop | invoke | internal =>
        rw [other_queue move rfl]
        simpa [history,receiveOn,sendOn,hit] using prior
      | send d v =>
        by_cases same : d = e
        · subst d
          rw [send_queue move]
          simpa [history,receiveOn,sendOn,hit,List.append_assoc] using
            congrArg (fun xs : List Nat => xs ++ [v]) prior
        · rw [other_queue move (by simp [messagesOn,same])]
          simpa [history,receiveOn,sendOn,hit,same] using prior
      | receive d v =>
        by_cases same : d = e
        · subst d
          rw [receive_queue move] at prior
          simpa [history,receiveOn,sendOn,hit,List.append_assoc] using prior
        · rw [other_queue move (by simp [messagesOn,same])]
          simpa [history,receiveOn,sendOn,hit,same] using prior

private theorem previous_link {e i : Fin n} : advance e 1 = i ↔ e = prev i := by
  constructor
  · intro h
    have back : prev (advance e 1) = e := by simp
    exact back.symm.trans (congrArg prev h)
  · rintro rfl
    change advance (advance i (n-1)) 1 = i
    rw [advance_add, show n-1+1 = n by have := NeZero.ne n; omega, advance_lap]

/-- A finite stream certificate bounds the output of the local evaluator
running on its predecessor's certified stream. -/
structure StreamCertificate (uid : Fin n → Nat) where
  stream : Fin n → List Nat
  closed : ∀ i steps, (referenceFrame (uid i) (stream (prev i)) steps).outgoing <+: stream i

def actualFrame (uid : Fin n → Nat) (cert : StreamCertificate uid)
    (r : Path (Config n) (Act n)) (i : Fin n) (k : Nat) : Local :=
  referenceFrame (uid i) (cert.stream (prev i)) (history r (internalAt i) k).length

/-- Every node has an exact real/reference frame match at the given cut. -/
def FrameConforms (uid : Fin n → Nat) (cert : StreamCertificate uid)
    (r : Path (Config n) (Act n)) (i : Fin n) (k : Nat) : Prop :=
  ∃ future, history r (receiveOn (prev i)) k ++ future = cert.stream (prev i) ∧
    FrameAgreement (history r (sendOn i) k) future (node (r.stateAt k) i) (actualFrame uid cert r i k)

private theorem sent_prefix {cert : StreamCertificate uid} {r : Path (Config n) (Act n)}
    {i : Fin n} {k : Nat} (agrees : FrameConforms uid cert r i k) :
    history r (sendOn i) k <+: cert.stream i := by
  obtain ⟨_,_,frame⟩ := agrees
  exact (show history r (sendOn i) k <+: (actualFrame uid cert r i k).outgoing from
    ⟨_,frame.outgoing⟩).trans (cert.closed i _)

private theorem future_head {cert : StreamCertificate uid} {r : Path (Config n) (Act n)}
    (run : r.IsExecution (network uid)) {e : Fin n} {k v : Nat} {q future : List Nat}
    (head : queue (r.stateAt k) e = v :: q)
    (futureClock : history r (receiveOn e) k ++ future = cert.stream e)
    (agrees : FrameConforms uid cert r e k) : ∃ later, future = v :: later := by
  obtain ⟨more,rest⟩ := sent_prefix agrees
  have link := link_history_balance run e k
  rw [head] at link
  have balance : history r (receiveOn e) k ++ future =
      history r (receiveOn e) k ++ (v :: (q ++ more)) := by
    rw [futureClock,← rest,← link,List.append_assoc]
    rfl
  exact ⟨_,List.append_cancel_left balance⟩

/-- Every legal failure-free execution stays within any closed stream
certificate. The claim refers to the actual history at each cutoff. -/
theorem stream_conformance {cert : StreamCertificate uid} {r : Path (Config n) (Act n)}
    (run : r.IsExecution (network uid)) (noStops : NoStops r) (k : Nat) :
    ∀ i, FrameConforms uid cert r i k := by
  induction k with
  | zero =>
    intro i
    refine ⟨cert.stream (prev i),rfl,?_⟩
    unfold actualFrame
    change FrameAgreement [] _ (node r.start i) {initial (uid i) with incoming := _}
    rw [initial_node run.1]
    exact ⟨rfl,rfl,rfl,Iff.rfl⟩
  | succ k inductionStep =>
    intro i
    cases hit : r.events.get? k with
    | none =>
      simpa [FrameConforms,actualFrame,Path.stateAt,history,hit] using inductionStep i
    | some event =>
      obtain ⟨a,t⟩ := event
      have move := run.2 _ _ _ hit
      obtain ⟨future,remaining,agrees⟩ := inductionStep i
      unfold FrameConforms
      rw [Path.poststate hit]
      cases a with
      | invoke _ x => exact x.elim
      | stop p => exact (noStops k p t hit).elim
      | send p v =>
        by_cases same : p = i
        · subst p
          obtain ⟨_,tail,head,changed⟩ := send_node move
          refine ⟨future,?_,?_⟩
          · simpa [history,receiveOn,hit] using remaining
          · have frameSame : actualFrame uid cert r i (k+1) = actualFrame uid cert r i k := by
              simp [actualFrame,history,internalAt,hit]
            rw [frameSame,changed]
            refine ⟨agrees.stage,?_,agrees.incoming,agrees.unselected⟩
            simpa [history,hit,sendOn,List.append_assoc,head] using agrees.outgoing
        · have localSame := other_node move (show i ≠ affectedNode (.send p v) from Ne.symm same)
          refine ⟨future,?_,?_⟩
          · simpa [history,receiveOn,hit] using remaining
          · simpa [actualFrame,history,internalAt,sendOn,hit,same,localSame] using agrees
      | receive e v =>
        have frameSame : actualFrame uid cert r i (k+1) = actualFrame uid cert r i k := by
          simp [actualFrame,history,internalAt,hit]
        by_cases recipient : advance e 1 = i
        · subst i
          have link : prev (advance e 1) = e := by simp
          rw [link] at remaining
          obtain ⟨later,rfl⟩ := future_head run (receive_queue move) remaining (inductionStep e)
          refine ⟨later,?_,?_⟩
          · simpa [history,receiveOn,hit,link,List.append_assoc] using remaining
          · rw [frameSame,receive_node move,never_stopped run noStops (advance e 1) k]
            simp only [Bool.false_eq_true,ite_false,history,hit,Option.bind_some,sendOn,
              Option.toList_none,List.append_nil]
            refine ⟨agrees.stage,agrees.outgoing,?_,agrees.unselected⟩
            simpa [List.append_assoc] using agrees.incoming
        · have link : e ≠ prev i := fun same => recipient (previous_link.2 same)
          rw [frameSame,other_node move (Ne.symm recipient)]
          exact ⟨future,by simpa [history,receiveOn,hit,link] using remaining,
            by simpa [history,sendOn,hit] using agrees⟩
      | internal p c =>
        by_cases same : p = i
        · subst p
          obtain ⟨chosen,next,refMove,frame⟩ := local_replay agrees (internal_node move).2
          have frameIs : actualFrame uid cert r i (k+1) = next := by
            have increment : (history r (internalAt i) (k+1)).length =
                (history r (internalAt i) k).length+1 := by simp [history,hit,internalAt]
            unfold actualFrame
            rw [increment,referenceFrame]
            change (perform (actualFrame uid cert r i k)
              (nextControl (actualFrame uid cert r i k))).getD (actualFrame uid cert r i k) = next
            simp [← chosen,refMove]
          rw [frameIs]
          exact ⟨future,by simpa [history,receiveOn,hit] using remaining,
            by simpa [history,sendOn,hit] using frame⟩
        · rw [other_node move (Ne.symm same)]
          exact ⟨future,by simpa [history,receiveOn,hit] using remaining,
            by simpa [actualFrame,history,internalAt,sendOn,hit,same] using agrees⟩
      | respond p u =>
        cases u
        have frameSame : actualFrame uid cert r i (k+1) = actualFrame uid cert r i k := by
          simp [actualFrame,history,internalAt,hit]
        rw [frameSame]
        by_cases same : p = i
        · subst p
          obtain ⟨_,selected,reported⟩ := respond_node move
          rw [reported]
          refine ⟨future,by simpa [history,receiveOn,hit] using remaining, ?_⟩
          simp only [history,hit,Option.bind_some,sendOn,Option.toList_none,List.append_nil]
          refine ⟨agrees.stage,agrees.outgoing,agrees.incoming,?_⟩
          have ref : (actualFrame uid cert r i k).status ≠ .searching := by
            intro unselected
            have prior := agrees.unselected.mpr unselected
            rw [selected] at prior
            contradiction
          simp [ref]
        · rw [other_node move (Ne.symm same)]
          exact ⟨future,by simpa [history,receiveOn,hit] using remaining,
            by simpa [history,sendOn,hit] using agrees⟩

/-- The stream certificate predicts the actual sends as a prefix, for any
failure-free interleaving. -/
theorem sends_refine_stream {cert : StreamCertificate uid} {r : Path (Config n) (Act n)}
    (run : r.IsExecution (network uid)) (noStops : NoStops r) (i : Fin n) (k : Nat) :
    history r (sendOn i) k <+: cert.stream i :=
  sent_prefix (stream_conformance run noStops k i)

/-- An actual announcement implies that the reference evaluator at that
process has reached a matching first read. -/
theorem announcer_reference_selected {cert : StreamCertificate uid} {r : Path (Config n) (Act n)}
    (run : r.IsExecution (network uid)) (live : NoStops r)
    {i : Fin n} {j : Nat} {t : Config n} (hit : r.events.get? j = some (.respond i (),t)) :
    (actualFrame uid cert r i j).status ≠ .searching := by
  intro referenceSearches
  obtain ⟨_,_,agrees⟩ := stream_conformance (cert := cert) run live j i
  have actual := agrees.unselected.mpr referenceSearches
  have elected := (respond_node (run.2 _ _ _ hit)).2.1
  rw [elected] at actual
  contradiction

open scoped BigOperators

omit [NeZero n] in
/-- The partition by source edge counts the original path's sends exactly. -/
theorem send_count_eq_sum (r : Path (Config n) (Act n)) (k : Nat) :
    PointToPoint.sendCount r k = ∑ i, (history r (sendOn i) k).length := by
  classical
  induction k with
  | zero => simp [PointToPoint.sendCount,history]
  | succ k prior =>
    cases hit : r.events.get? k with
    | none => simpa [PointToPoint.sendCount,Word.count_succ,history,hit] using prior
    | some event =>
      obtain ⟨a,t⟩ := event
      cases a with
      | receive | respond | invoke | internal | stop =>
        simpa [PointToPoint.sendCount,Word.count_succ,history,sendOn,hit] using prior
      | send i v =>
        rw [PointToPoint.sendCount_at_send hit,prior]
        have split (j : Fin n) :
            (history r (sendOn j) (k+1)).length =
              (history r (sendOn j) k).length + if j = i then 1 else 0 := by
          by_cases eq : j = i
          · subst j
            simp [history,sendOn,hit]
          · simp [history,sendOn,hit,eq,Ne.symm eq]
        simp_rw [split]
        rw [Finset.sum_add_distrib]
        simp [Finset.sum_ite_eq']

/-- The lengths of a closed stream certificate bound every initialized
failure-free execution's actual send count. -/
theorem send_count_le_stream_lengths {cert : StreamCertificate uid} {r : Path (Config n) (Act n)}
    (run : r.IsExecution (network uid)) (live : NoStops r) (k : Nat) :
    PointToPoint.sendCount r k ≤ ∑ i, (cert.stream i).length := by
  rw [send_count_eq_sum]
  apply Finset.sum_le_sum
  intro i _
  exact (sends_refine_stream (cert := cert) run live i k).length_le

end DistributedAlgorithms.AsyncPeterson
