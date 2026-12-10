import DistributedAlgorithms.IOA.AsyncGHSAcceptTraffic
import DistributedAlgorithms.IOA.AsyncGHSInitiateLevel

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- A settled Initiate starts at a real lower-level Connect absorption
whose input has an earlier physical Connect and matching advertised level. -/
structure SettledAbsorption (G : Links Node Port) (r : Path (Config Node Port) (Action Node Port))
    (e : Port) (stage level core : Nat) where
  incomingLevel : Nat
  connectSend : Nat
  afterConnectSend : Config Node Port
  afterStage : Config Node Port
  tail : List (Port × Packet)
  earlier : connectSend < stage
  connect : r.events.get? connectSend =
    some (.send (G.reverse e) (.connect incomingLevel),afterConnectSend)
  connectSenderLevel : (r.stateAt connectSend (.inl (G.target e))).level = incomingLevel
  connectSenderBranch : HasBranch (r.stateAt connectSend) (G.target e) (G.reverse e)
  service : r.events.get? stage = some (.internal (G.source e) (),afterStage)
  head : (r.stateAt stage (.inl (G.source e))).inbox = (e,.connect incomingLevel) :: tail
  lower : incomingLevel < level
  wokenLevel :
    (wake (G.incident (G.source e)) G.weight
      {r.stateAt stage (.inl (G.source e)) with inbox := tail}).level = level
  wokenCore :
    (wake (G.incident (G.source e)) G.weight
      {r.stateAt stage (.inl (G.source e)) with inbox := tail}).core = some core
  notSearching :
    (wake (G.incident (G.source e)) G.weight
      {r.stateAt stage (.inl (G.source e)) with inbox := tail}).phase ≠ .searching

/-- Each hop in a settled Initiate history is a physical send, with an
actual lower Connect at the root and a matching received Initiate at each
relay. A relay never outputs back on its own input port. -/
inductive SettledInitiateChain (G : Links Node Port)
    (r : Path (Config Node Port) (Action Node Port)) (level core : Nat) :
    Port → Nat → Prop where
  | absorb {e n b t} (earlier : b < n)
      (source : SettledAbsorption G r e b level core)
      (sent : r.events.get? n = some (.send e (.initiate level core .settled),t)) :
      SettledInitiateChain G r level core e n
  | relay {e p n b d k tail u v t}
      (previous : SettledInitiateChain G r level core (G.reverse p) k)
      (beforeReceive : k < d) (beforeService : d < b) (beforeSend : b < n)
      (different : e ≠ p) (branch : HasBranch (r.stateAt b) (G.source e) e)
      (received : r.events.get? d = some (.receive (G.reverse p) (.initiate level core .settled),v))
      (service : r.events.get? b = some (.internal (G.source e) (),u))
      (head : (r.stateAt b (.inl (G.source e))).inbox = (p,.initiate level core .settled) :: tail)
      (sent : r.events.get? n = some (.send e (.initiate level core .settled),t)) :
      SettledInitiateChain G r level core e n

/-- Every actual settled Initiate send has the entire causal absorption
and relay chain. The backward traversal decreases the send index. -/
theorem sent_settled_initiate_has_chain (run : r.IsExecution (network G)) (n : Nat)
    {e l f m t} (sent : r.events.get? n = some (.send e (.initiate l f m),t))
    (mode : m = .settled) : SettledInitiateChain G r l f e n := by
  induction n using Nat.strong_induction_on generalizing e l f m t with
  | ind n ih =>
    obtain ⟨b,prior,u,p,packet,tail,service,head,cause⟩ := sent_initiate_has_origin run sent
    cases cause with
    | forward _ branch different =>
      subst m
      obtain ⟨_,d,before,v,received⟩ :=
        inbox_packet_has_receive run b (head ▸ List.mem_cons_self ..)
      obtain ⟨k,early,w,earlierSend,_⟩ := receive_has_wire_residence run received
      exact .relay (ih k (early.trans (before.trans prior)) earlierSend rfl)
        early before prior different branch received service head sent
    | absorb lower name =>
      have noSearch : (wake (G.incident (G.source e)) G.weight
          {r.stateAt b (.inl (G.source e)) with inbox := tail}).phase ≠ .searching := by
        intro searching
        rw [ite_eq_left searching] at mode
        cases mode
      obtain ⟨_,k,before,v,connect,level,marked⟩ :=
        inbox_connect_has_level_witness run (head ▸ List.mem_cons_self ..)
      exact .absorb prior ⟨_,k,v,u,tail,before,connect,level,marked,service,head,
        lower,rfl,name,noSearch⟩ (mode ▸ sent)
    | announce => cases mode

/-- A settled installation is reached by an actual physical settled chain
whose last wire delivers the installed payload. -/
theorem settled_installation_has_chain (run : r.IsExecution (network G))
    {n i p l f t tail} (_event : r.events.get? n = some (.internal i (),t))
    (head : (r.stateAt n (.inl i)).inbox = (p,.initiate l f .settled) :: tail) :
    G.source p = i ∧ ∃ k d, k < d ∧ d < n ∧
      SettledInitiateChain G r l f (G.reverse p) k ∧
      ∃ u, r.events.get? d = some (.receive (G.reverse p) (.initiate l f .settled),u) := by
  obtain ⟨owner,d,earlier,u,received⟩ :=
    inbox_packet_has_receive run n (head ▸ List.mem_cons_self ..)
  obtain ⟨k,before,_,sent,_⟩ := receive_has_wire_residence run received
  exact ⟨owner,k,d,before,earlier,sent_settled_initiate_has_chain run k sent rfl,u,received⟩

omit [DecidableEq Node] in
/-- The chain root is a strict absorption that produced the settled mode. -/
theorem SettledInitiateChain.has_absorption {l f e n} (chain : SettledInitiateChain G r l f e n) :
    ∃ root stage, stage < n ∧ Nonempty (SettledAbsorption G r root stage l f) := by
  induction chain with
  | absorb before source _ => exact ⟨_,_,before,⟨source⟩⟩
  | relay _ beforeReceive beforeService beforeSend _ _ _ _ _ _ ih =>
    obtain ⟨root,stage,prior,source⟩ := ih
    exact ⟨root,stage,prior.trans (beforeReceive.trans (beforeService.trans beforeSend)),source⟩

/-- At the root of a settled wave, the accepting endpoint was already in
the settled phase and the completed absorption leaves both port marks Branch. -/
theorem SettledAbsorption.settled_and_reciprocal
    (run : r.IsExecution (network G)) {e b l f} (root : SettledAbsorption G r e b l f) :
    (r.stateAt b (.inl (G.source e))).phase = .settled ∧
    HasBranch root.afterStage (G.source e) e ∧
    HasBranch root.afterStage (G.target e) (G.reverse e) := by
  let i := G.source e
  let s : State Port := r.stateAt b (.inl i)
  let rest := {s with inbox := root.tail}
  have sleepZero (asleep : s.phase = .asleep) : s.level = 0 :=
    coreless_level_invariant.stateAt run b i (sleeping_core_invariant.stateAt run b i asleep)
  have awake : s.phase ≠ .asleep := by
    intro asleep
    have same : (wake (G.incident i) G.weight rest).level = s.level :=
      wake_keeps_level_of_sleep_zero (s := rest) sleepZero
    have zero := root.wokenLevel.symm.trans (same.trans (sleepZero asleep))
    have impossible : root.incomingLevel < 0 := by simpa only [zero] using root.lower
    exact Nat.not_lt_zero _ impossible
  have part : Participates (process G i) s (.internal i ()) (root.afterStage (.inl i)) :=
    (run.2 b _ _ root.service).2 (.inl i)
  have move : localStep G i s (.internal i ()) (root.afterStage (.inl i)) := by
    simpa [Participates,process,PointToPoint.role,PointToPoint.control] using part
  have nonhalted := move.2.2.1
  have nonsearching := root.notSearching
  change (wake (G.incident i) G.weight rest).phase ≠ .searching at nonsearching
  have wakeIdentity : wake (G.incident i) G.weight rest = rest := by
    unfold wake
    exact ite_eq_right awake
  rw [wakeIdentity] at nonsearching
  have phase : s.phase = .settled := by
    cases eq : s.phase with
    | asleep => exact (awake eq).elim
    | searching => exact (nonsearching eq).elim
    | settled => rfl
    | halted => exact (nonhalted eq).elim
  refine ⟨phase,?_,?_⟩
  · unfold HasBranch
    rw [service_head_effect run.2 root.service root.head]
    have lower : root.incomingLevel < (wake (G.incident i) G.weight rest).level :=
      root.wokenLevel.symm ▸ root.lower
    change (receiveConnect (G.incident i) G.weight rest e root.incomingLevel).status e = .branch
    unfold receiveConnect
    dsimp only
    rw [ite_eq_left lower]
    split
    · simp [select]
    · split <;> simp [emit,select]
  · have post : r.stateAt (b+1) = root.afterStage := by simp only [Path.stateAt,root.service]
    exact post ▸ branch_persists run.2 (show root.connectSend ≤ b+1 from
      root.earlier.le.trans (Nat.le_succ b)) root.connectSenderBranch

/-- A settled Initiate advertises the physical sender's current level.
Only searching announcements can advertise a successor level. -/
theorem sent_settled_initiate_has_sender_level (run : r.IsExecution (network G))
    {n e l f t} (sent : r.events.get? n = some (.send e (.initiate l f .settled),t)) :
    (r.stateAt n (.inl (G.source e))).level = l := by
  obtain ⟨_,_,_,_,_,kind⟩ := sent_initiate_handler_cases run sent
  rcases kind with ⟨level,_⟩ | ⟨_,_,_,_,kind⟩
  · exact level.symm
  · rcases kind with ⟨_,level⟩ | ⟨_,_,_,mode⟩
    · exact level.symm
    · cases mode

/-- The last physical send in a settled chain carries the sender's level. -/
theorem SettledInitiateChain.sender_level (run : r.IsExecution (network G))
    {l f e n} (chain : SettledInitiateChain G r l f e n) :
    (r.stateAt n (.inl (G.source e))).level = l := by
  cases chain with
  | absorb _ _ sent => exact sent_settled_initiate_has_sender_level run sent
  | relay _ _ _ _ _ _ _ _ _ sent => exact sent_settled_initiate_has_sender_level run sent

/-- The root already had its announced level before absorbing the Connect. -/
theorem SettledAbsorption.root_level (run : r.IsExecution (network G))
    {b e l f} (root : SettledAbsorption G r e b l f) :
    (r.stateAt b (.inl (G.source e))).level = l := by
  have notSleep : (r.stateAt b (.inl (G.source e))).phase ≠ .asleep := by
    rw [(root.settled_and_reciprocal run).1]
    simp
  simpa [wake,notSleep] using root.wokenLevel

/-- The settled wave that crosses a local level threshold comes from
an already higher-level absorption and an already higher-level last sender. -/
structure SettledThresholdOrigin (G : Links Node Port)
    (r : Path (Config Node Port) (Action Node Port))
    (i : Node) (k : Nat) (input : Port) (threshold level core : Nat) where
  send : Nat
  delivery : Nat
  stage : Nat
  root : Port
  absorption : SettledAbsorption G r root stage level core
  stageBeforeSend : stage < send
  sendBeforeDelivery : send < delivery
  deliveryBeforeInstall : delivery < k
  chain : SettledInitiateChain G r level core (G.reverse input) send
  rootSenderOther : G.source root ≠ i
  lastSenderOther : G.source (G.reverse input) ≠ i
  requesterConnectBelow : G.target root = i → absorption.incomingLevel < threshold

theorem settled_threshold_installation_has_origin (run : r.IsExecution (network G))
    {k i p threshold l f t tail}
    (event : r.events.get? k = some (.internal i (),t))
    (head : (r.stateAt k (.inl i)).inbox = (p,.initiate l f .settled) :: tail)
    (below : (r.stateAt k (.inl i)).level < threshold) (crossed : threshold ≤ l)
    (noDrop : ∀ j < k, (r.stateAt j (.inl i)).level ≤ (r.stateAt (j+1) (.inl i)).level) :
    Nonempty (SettledThresholdOrigin G r i k p threshold l f) := by
  obtain ⟨_,send,delivery,sendBefore,deliveryBefore,chain,_⟩ :=
    settled_installation_has_chain run event head
  obtain ⟨root,stage,stageBefore,⟨absorption⟩⟩ := chain.has_absorption
  have sendBeforeInstall := sendBefore.trans deliveryBefore
  have stageBeforeInstall := stageBefore.trans sendBeforeInstall
  have earlierBelow {j : Nat} (prior : j ≤ k) : (r.stateAt j (.inl i)).level < threshold := by
    have ordered : ∀ n, j ≤ n → n ≤ k →
        (r.stateAt j (.inl i)).level ≤ (r.stateAt n (.inl i)).level := by
      intro n up
      induction up with
      | refl => exact fun _ => le_rfl
      | @step n _ ih =>
        intro stop
        exact (ih (Nat.le_of_succ_le stop)).trans (noDrop n (Nat.lt_of_succ_le stop))
    exact (ordered k prior le_rfl).trans_lt below
  have different {j e} (prior : j ≤ k) (high : (r.stateAt j (.inl (G.source e))).level = l) :
      G.source e ≠ i := by
    intro same
    rw [same] at high
    exact (Nat.not_lt_of_ge crossed) (high ▸ earlierBelow prior)
  refine ⟨⟨send,delivery,stage,root,absorption,stageBefore,sendBefore,deliveryBefore,chain,
    different stageBeforeInstall.le (absorption.root_level run),
    different sendBeforeInstall.le (chain.sender_level run),?_⟩⟩
  intro same
  have low := earlierBelow (absorption.earlier.trans stageBeforeInstall).le
  have advertised := absorption.connectSenderLevel
  rw [same] at advertised
  exact advertised ▸ low

/-- If the Basic Accept exchange's probe tag changed, the intervening
installation has an earlier strict absorption and an actual settled chain. -/
theorem buffered_basic_accept_tag_change_has_settled_absorption (run : r.IsExecution (network G))
    {n i p} (mem : (p,Packet.accept) ∈ (r.stateAt n (.inl i)).inbox)
    (basic : (r.stateAt n (.inl i)).status p = .basic)
    (counts : ∀ k ≤ n, ProbeMessageInvariant G (r.stateAt k)) :
    ∃ x : AcceptExchange G r n i p,
      ((r.stateAt n (.inl i)).level ≠ x.testLevel ∨ (r.stateAt n (.inl i)).core ≠ x.testCore) →
        ∃ k, x.testSend < k ∧ k < n ∧ ∃ t q l f tail j d,
          r.events.get? k = some (.internal i (),t) ∧
          (r.stateAt k (.inl i)).inbox = (q,.initiate l f .settled) :: tail ∧
          j < d ∧ d < k ∧ SettledInitiateChain G r l f (G.reverse q) j ∧
          ∃ root stage, stage < j ∧ ∃ _absorption : SettledAbsorption G r root stage l f,
            (r.stateAt stage (.inl (G.source root))).phase = .settled ∧
            HasBranch (r.stateAt k) (G.source root) root ∧
            HasBranch (r.stateAt k) (G.target root) (G.reverse root) ∧
            (G.target root = i → G.reverse root ≠ p) := by
  obtain ⟨x,changed⟩ := buffered_basic_accept_tag_change_requires_settled run mem basic counts
  refine ⟨x,fun differs => ?_⟩
  obtain ⟨k,start,finish,t,q,l,f,tail,event,head,_⟩ := changed differs
  have strict : x.testSend < k := by
    rcases start.eq_or_lt with same | earlier
    · subst k
      have incompatible := congrArg Prod.fst (Option.some.inj (x.testSendEvent.symm.trans event))
      cases incompatible
    · exact earlier
  obtain ⟨_,j,d,beforeDelivery,beforeService,chain,_⟩ :=
    settled_installation_has_chain run event head
  obtain ⟨root,stage,prior,⟨absorption⟩⟩ := chain.has_absorption
  obtain ⟨phase,localMark,remoteMark⟩ := absorption.settled_and_reciprocal run
  have post : r.stateAt (stage+1) = absorption.afterStage := by simp only [Path.stateAt,absorption.service]
  have beforeInstall : stage+1 ≤ k := prior.trans (beforeDelivery.trans beforeService)
  have localLater := branch_persists run.2 beforeInstall (post.symm ▸ localMark)
  have remoteLater := branch_persists run.2 beforeInstall (post.symm ▸ remoteMark)
  refine ⟨k,strict,finish,t,q,l,f,tail,j,d,event,head,beforeDelivery,beforeService,chain,
    root,stage,prior,absorption,phase,localLater,remoteLater,?_⟩
  intro target samePort
  have atAccept := branch_persists run.2 finish.le remoteLater
  unfold HasBranch at atAccept
  rw [target,samePort,basic] at atAccept
  cases atAccept


end DistributedAlgorithms.GHS.Protocol

