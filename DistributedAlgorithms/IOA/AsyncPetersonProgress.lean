import DistributedAlgorithms.IOA.AsyncPetersonPhases

/-! Bounded local progress as a step toward fair termination. -/
namespace DistributedAlgorithms.AsyncPeterson

open IOA DistributedAlgorithms.Ring

variable {n : Nat} [NeZero n] {uid : Fin n → Nat}

private theorem chain_evaluator_stops {blocks : List (PhaseLayout n)}
    (chain : PhaseChain (fun i => some (uid i)) blocks (fun _ => none)) (i : Fin n) :
    ∃ steps, perform (referenceFrame (uid i) (streamOf blocks (prev i)) steps)
      (nextControl (referenceFrame (uid i) (streamOf blocks (prev i)) steps)) = none := by
  have start : AtPhaseBoundary (some (uid i)) [] (initial (uid i)) := ⟨rfl,rfl,rfl⟩
  obtain ⟨trace,t,controls,finished⟩ := chain.evaluate i start
  have fromInitial : ControlRun (referenceFrame (uid i) (streamOf blocks (prev i)) 0) trace t := by
    simpa [referenceFrame,withMoreInput,initial] using controls
  have reached : referenceFrame (uid i) (streamOf blocks (prev i)) trace.length = t :=
    by simpa using fromInitial.reference_replay
  refine ⟨trace.length,?_⟩
  rw [reached]
  simp [nextControl,perform,finished.mode,phaseMode,finished.incoming]

/-- A closed certificate with a finite terminal reference evaluator at every
node bounds both sends and endpoint computation. -/
def TerminalCertificate (uid : Fin n → Nat) (cert : StreamCertificate uid) : Prop :=
  ∀ i, ∃ steps, perform (referenceFrame (uid i) (cert.stream (prev i)) steps)
    (nextControl (referenceFrame (uid i) (cert.stream (prev i)) steps)) = none

theorem phase_certificate_terminal {blocks : List (PhaseLayout n)}
    (chain : PhaseChain (fun i => some (uid i)) blocks (fun _ => none)) :
    TerminalCertificate uid (certificate_of_phase_chain uid chain) :=
  chain_evaluator_stops chain

/-- The real endpoint cannot execute an internal action after reaching
its terminal reference frame, even if older network events interleave. -/
theorem internal_count_le_terminal {r : Path (Config n) (Act n)} {cert : StreamCertificate uid}
    (run : r.IsExecution (network uid)) (live : NoStops r) (i : Fin n) (cap : Nat)
    (terminal : perform (referenceFrame (uid i) (cert.stream (prev i)) cap)
      (nextControl (referenceFrame (uid i) (cert.stream (prev i)) cap)) = none) (k : Nat) :
    (history r (internalAt i) k).length ≤ cap := by
  induction k with
  | zero => simp [history]
  | succ k prior =>
    cases hit : r.events.get? k with
    | none => simpa [history,hit] using prior
    | some event =>
      obtain ⟨label,t⟩ := event
      cases label
      case internal j step =>
        by_cases same : j = i
        · subst j
          have command := (internal_node (run.2 _ _ _ hit)).2
          obtain ⟨future,_,agrees⟩ := stream_conformance (cert := cert) run live k i
          obtain ⟨commandMatches,next,evaluated,_⟩ := local_replay agrees command
          have neverReached : (history r (internalAt i) k).length ≠ cap := by
            intro reached
            rw [commandMatches] at evaluated
            simp [actualFrame,reached,terminal] at evaluated
          have before : (history r (internalAt i) k).length + 1 ≤ cap := by omega
          simpa [history,internalAt,hit] using before
        · simpa [history,internalAt,hit,same] using prior
      all_goals simpa [history,internalAt,hit] using prior

omit [NeZero n] in
private theorem history_length_mono {Payload : Type} (r : Path (Config n) (Act n))
    (select : Act n → Option Payload) {a b : Nat} (order : a ≤ b) :
    (history r select a).length ≤ (history r select b).length := by
  induction order with
  | refl => rfl
  | @step k le ind =>
    simp only [history,List.length_append]
    omega

omit [NeZero n] in
private theorem eventually_no_event_with {Payload : Type} (r : Path (Config n) (Act n))
    (select : Act n → Option Payload) (cap : Nat) (bound : ∀ j, (history r select j).length ≤ cap) :
    ∃ k, ∀ j ≥ k, ∀ a t payload, r.events.get? j = some (a,t) → select a ≠ some payload := by
  classical
  let count (j : Nat) := (history r select j).length
  let reached := fun c => ∃ j, count j = c
  obtain ⟨k,highest⟩ := Nat.findGreatest_spec (P := reached) (bound 0) ⟨0,rfl⟩
  have largest (j : Nat) : count j ≤ count k := by
    rw [highest]
    exact Nat.le_findGreatest (P := reached) (bound j) ⟨j,rfl⟩
  refine ⟨k,?_⟩
  intro j later a t payload hit chosen
  have mono : count k ≤ count j := history_length_mono r select later
  have step : count (j+1) = count j + 1 := by simp [count,history,hit,chosen]
  have forbid := largest (j+1)
  omega

/-- Each process has a last internal action if it takes any. -/
theorem eventually_no_internal_at {r : Path (Config n) (Act n)} {cert : StreamCertificate uid}
    (run : r.IsExecution (network uid)) (live : NoStops r)
    (certEnds : TerminalCertificate uid cert) (i : Fin n) :
    ∃ k, ∀ j ≥ k, ∀ c t, r.events.get? j ≠ some (.internal i c,t) := by
  obtain ⟨cap,terminal⟩ := certEnds i
  obtain ⟨k,quiet⟩ := eventually_no_event_with r (internalAt i) cap
    (internal_count_le_terminal run live i cap terminal)
  exact ⟨k,fun j later c t hit => quiet j later (.internal i c) t c hit (by simp [internalAt])⟩

private theorem reported_persists {s t : Config n} {a : Act n}
    (move : (network uid).step s a t) (i : Fin n) (old : (node s i).status = .reported) :
    (node t i).status = .reported := by
  by_cases other : i ≠ affectedNode a
  · rwa [other_node move other]
  · have same : i = affectedNode a := by simpa using other
    subst i
    cases a with
    | invoke _ x => exact x.elim
    | send i v =>
      obtain ⟨_,_,_,changed⟩ := send_node move
      simp only [affectedNode]
      rw [changed]
      exact old
    | receive e v =>
      simp only [affectedNode]
      rw [receive_node move]
      split <;> exact old
    | internal i c =>
      simp only [affectedNode] at old ⊢
      rcases control_status (internal_node move).2 with same | ⟨_,_,_,_,_,searches,_⟩
      · exact same.trans old
      · rw [old] at searches
        contradiction
    | respond i u =>
      cases u
      simp only [affectedNode]
      rw [(respond_node move).2.2]
    | stop i =>
      simp only [affectedNode]
      rw [stop_node move]
      exact old

/-- Once the visible announcement occurs, its latch prevents another. -/
theorem announce_once {r : Path (Config n) (Act n)} (run : r.IsExecution (network uid))
    {i : Fin n} {j k : Nat} {s t : Config n}
    (first : r.events.get? j = some (.respond i (),s))
    (second : r.events.get? k = some (.respond i (),t)) : j = k := by
  have noLater {a b : Nat} {x y : Config n} (before : a < b)
      (earlier : r.events.get? a = some (.respond i (),x))
      (later : r.events.get? b = some (.respond i (),y)) : False := by
    have after : (node (r.stateAt (a+1)) i).status = .reported := by
      rw [Path.poststate earlier,(respond_node (run.2 _ _ _ earlier)).2.2]
    have stable := Path.preserves_from run.2
      (Q := fun s => (node s i).status = .reported) (fun step => reported_persists step i) before after
    have chosen := (respond_node (run.2 _ _ _ later)).2.1
    rw [stable] at chosen
    contradiction
  rcases Nat.lt_trichotomy j k with lt | eq | gt
  · exact (noLater lt first second).elim
  · exact eq
  · exact (noLater gt second first).elim

private theorem eventually_no_report {r : Path (Config n) (Act n)}
    (run : r.IsExecution (network uid)) (i : Fin n) :
    ∃ k, ∀ j ≥ k, ∀ t, r.events.get? j ≠ some (.respond i (),t) := by
  classical
  by_cases has : ∃ j t, r.events.get? j = some (.respond i (),t)
  · obtain ⟨j,t,hit⟩ := has
    refine ⟨j+1,?_⟩
    intro k le s later
    have same := announce_once run hit later
    omega
  · exact ⟨0,fun _ _ _ hit => has ⟨_,_,hit⟩⟩

/-- With terminal stream certificates, every stop-free execution contains
only finitely many actual events. Fairness will force its final state to
have no enabled task. -/
theorem eventually_no_events {r : Path (Config n) (Act n)} {cert : StreamCertificate uid}
    (run : r.IsExecution (network uid)) (live : NoStops r)
    (certEnds : TerminalCertificate uid cert) :
    ∃ k, ∀ j ≥ k, r.events.get? j = none := by
  classical
  have cutoff (i : Fin n) :
      ∃ k, ∀ j ≥ k, ∀ t,
        (∀ v, r.events.get? j ≠ some (.send i v,t)) ∧
        (∀ v, r.events.get? j ≠ some (.receive i v,t)) ∧
        (∀ c, r.events.get? j ≠ some (.internal i c,t)) ∧
        r.events.get? j ≠ some (.respond i (),t) := by
    have sent (j : Nat) := (sends_refine_stream (cert := cert) run live i j).length_le
    have delivered (j : Nat) : (history r (receiveOn i) j).length ≤ (cert.stream i).length := by
      have sums := congrArg List.length (link_history_balance run i j)
      rw [List.length_append] at sums
      have bound := sent j
      omega
    obtain ⟨a,noSend⟩ := eventually_no_event_with r (sendOn i) (cert.stream i).length sent
    obtain ⟨b,noReceive⟩ := eventually_no_event_with r (receiveOn i) (cert.stream i).length delivered
    obtain ⟨c,noInternal⟩ := eventually_no_internal_at run live certEnds i
    obtain ⟨d,noReport⟩ := eventually_no_report run i
    refine ⟨a+b+c+d,?_⟩
    intro j past t
    exact ⟨fun v hit => noSend j (by omega) (.send i v) t v hit (by simp [sendOn]),
      fun v hit => noReceive j (by omega) (.receive i v) t v hit (by simp [receiveOn]),
      fun action => noInternal j (by omega) action t, noReport j (by omega) t⟩
  let cut (i : Fin n) := (cutoff i).choose
  let last := Finset.univ.sup cut
  refine ⟨last,?_⟩
  intro j after
  cases hit : r.events.get? j with
  | none => rfl
  | some event =>
    obtain ⟨a,t⟩ := event
    have past (i : Fin n) : cut i ≤ j := le_trans
      (Finset.le_sup (f := cut) (Finset.mem_univ i)) after
    exfalso
    cases a with
    | invoke _ x => exact x.elim
    | stop i => exact live j i t hit
    | send i v => exact ((cutoff i).choose_spec j (past i) t).1 v hit
    | receive i v => exact ((cutoff i).choose_spec j (past i) t).2.1 v hit
    | internal i c => exact ((cutoff i).choose_spec j (past i) t).2.2.1 c hit
    | respond i u =>
      cases u
      exact ((cutoff i).choose_spec j (past i) t).2.2.2 hit

omit [NeZero n] in
private theorem state_stays_after {r : Path (Config n) (Act n)} {k j : Nat}
    (cut : ∀ a ≥ k, r.events.get? a = none) (later : k ≤ j) :
    r.stateAt j = r.stateAt k := by
  induction later with
  | refl => rfl
  | @step a le prior =>
    simp [Path.stateAt,cut a le,prior]

/-- Every fair failure-free execution reaches a quiescent state. This
asserts that the state has no enabled task and remains constant. -/
theorem eventually_quiescent {r : Path (Config n) (Act n)} {cert : StreamCertificate uid}
    (fair : r.IsFairExecution (tasks uid)) (live : NoStops r)
    (certEnds : TerminalCertificate uid cert) :
    ∃ k, (∀ j ≥ k, r.stateAt j = r.stateAt k) ∧
      ∀ task, ¬ (tasks uid).Enabled task (r.stateAt k) := by
  obtain ⟨k,cut⟩ := eventually_no_events fair.1 live certEnds
  refine ⟨k,fun _ later => state_stays_after cut later,?_⟩
  intro task enabled
  rcases fair.2 task with occurs | disabled
  · obtain ⟨j,later,a,t,hit,_⟩ := occurs k
    rw [cut j later] at hit
    contradiction
  · obtain ⟨j,later,off⟩ := disabled k
    rw [state_stays_after cut later] at off
    exact off enabled

private theorem compare_enabled_locally {s : Local} {own middle other : Nat}
    (mode : s.stage = .compare own middle other) : ∃ action t, perform s action = some t := by
  rcases compare_progress mode with ⟨t,move⟩ | ⟨t,move⟩
  · exact ⟨.advance,t,move⟩
  · exact ⟨.retire,t,move⟩

private theorem input_enables_locally {s : Local} (waiting : s.incoming ≠ []) :
    ∃ action t, perform s action = some t := by
  cases h : s.incoming with
  | nil => exact (waiting h).elim
  | cons value tail =>
    cases mode : s.stage with
    | first candidate =>
      exact ⟨.first, {s with
        stage := .second candidate value
        status := if value = candidate ∧ s.status = .searching then .chosen else s.status
        incoming := tail
        outgoing := s.outgoing ++ [value]}, by simp [perform,mode,h]⟩
    | second candidate firstSeen =>
      exact ⟨.second, {s with stage := .compare candidate firstSeen value, incoming := tail},
        by simp [perform,mode,h]⟩
    | relay =>
      exact ⟨.relay, {s with incoming := tail, outgoing := s.outgoing ++ [value]},
        by simp [perform,mode,h]⟩
    | compare => exact compare_enabled_locally mode

/-- At quiescence every FIFO is empty, every remaining local control step
is disabled, and every selected process has already reported. -/
theorem quiescent_shape {s : Config n} (active : ∀ i, (node s i).stopped = false)
    (disabled : ∀ c, ¬ (tasks uid).Enabled c s) (i : Fin n) :
    (node s i).outgoing = [] ∧ queue s i = [] ∧ (node s i).incoming = [] ∧
    (∀ c, perform (node s i) c = none) ∧ (node s i).status ≠ .chosen := by
  have taskAt := family_task_enabled_iff (PointToPoint.compatible (endpoints uid))
    (PointToPoint.localTasks (endpoints uid) (processTasks uid)) s
  have noInternal (c : Control) : perform (node s i) c = none := by
    cases step : perform (node s i) c with
    | none => rfl
    | some t =>
      exfalso
      apply disabled ⟨.inl i,(1 : Fin 3)⟩
      apply (taskAt (.inl i) (1 : Fin 3)).2
      exact ⟨.internal i c,t,⟨rfl,rfl⟩,rfl,active i,step⟩
  refine ⟨?_,?_,?_,noInternal,?_⟩
  · cases waiting : (node s i).outgoing with
    | nil => rfl
    | cons v rest =>
      exfalso
      apply disabled ⟨.inl i,(0 : Fin 3)⟩
      apply (taskAt (.inl i) (0 : Fin 3)).2
      exact ⟨.send i v,{node s i with outgoing := rest},⟨rfl,rfl⟩,rfl,active i,rest,waiting,rfl⟩
  · by_contra waiting
    apply disabled ⟨.inr i,()⟩
    apply (taskAt (.inr i) ()).2
    exact (LabeledFIFO.deliveryTask_enabled_iff (PointToPoint.port i)
      (PointToPoint.Action.receive (Node := Fin n) (Input := Empty) (Output := Unit)
        (Local := Control) i) (by intro p; simp [PointToPoint.port]) (queue s i)).2 waiting
  · by_contra waiting
    obtain ⟨c,t,step⟩ := input_enables_locally waiting
    rw [noInternal c] at step
    contradiction
  · intro selected
    apply disabled ⟨.inl i,(2 : Fin 3)⟩
    apply (taskAt (.inl i) (2 : Fin 3)).2
    exact ⟨.respond i (),{node s i with status := .reported},⟨rfl,rfl⟩,rfl,active i,selected,rfl⟩

private theorem reported_from_previous_or_output {s t : Config n} {a : Act n}
    (move : (network uid).step s a t) (i : Fin n) (reported : (node t i).status = .reported) :
    (node s i).status = .reported ∨ a = .respond i () := by
  by_cases other : i ≠ affectedNode a
  · exact Or.inl ((congrArg Local.status (other_node move other)).symm.trans reported)
  · have same : i = affectedNode a := by simpa using other
    subst i
    cases a with
    | invoke _ x => exact x.elim
    | send i v =>
      obtain ⟨_,_,_,changed⟩ := send_node move
      simp only [affectedNode] at reported ⊢
      rw [changed] at reported
      exact Or.inl reported
    | receive e v =>
      simp only [affectedNode] at reported ⊢
      rw [receive_node move] at reported
      split at reported <;> exact Or.inl reported
    | internal i c =>
      simp only [affectedNode] at reported ⊢
      rcases control_status (internal_node move).2 with same | ⟨_,_,_,_,_,_,chosen⟩
      · exact Or.inl (same.symm.trans reported)
      · rw [chosen] at reported
        contradiction
    | respond i u =>
      cases u
      exact Or.inr rfl
    | stop i =>
      simp only [affectedNode] at reported ⊢
      rw [stop_node move] at reported
      exact Or.inl reported

theorem reported_has_output {r : Path (Config n) (Act n)}
    (run : r.IsExecution (network uid)) (i : Fin n) (k : Nat)
    (reported : (node (r.stateAt k) i).status = .reported) :
    ∃ j t, r.events.get? j = some (.respond i (),t) := by
  induction k with
  | zero =>
    change (node r.start i).status = .reported at reported
    rw [initial_node run.1] at reported
    contradiction
  | succ k prior =>
    cases hit : r.events.get? k with
    | none => exact prior (by simpa [Path.stateAt,hit] using reported)
    | some event =>
      obtain ⟨a,t⟩ := event
      rw [Path.poststate hit] at reported
      rcases reported_from_previous_or_output (run.2 _ _ _ hit) i reported with older | said
      · exact prior older
      · subst a
        exact ⟨k,t,hit⟩

end DistributedAlgorithms.AsyncPeterson
