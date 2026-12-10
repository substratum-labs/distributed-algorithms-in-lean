import DistributedAlgorithms.IOA.AsyncFloodMaxProgress

namespace DistributedAlgorithms.AsyncFloodMax

open IOA
open IOA.PointToPoint (Topology)
open scoped BigOperators

variable {Node Edge : Type} [Fintype Node] [DecidableEq Node] [DecidableEq Edge] [Fintype Edge]
variable {G : Topology Node Edge} {diameter : Nat} {uid : Node → Nat}
variable {s : Config Node Edge}

private theorem quiet_component (quiet : ∀ task, ¬ (tasks G diameter uid).Enabled task s)
    (c : PointToPoint.Component Node Edge)
    (job : (PointToPoint.localTasks (endpoints G diameter uid)
      (fun i => processTasks G diameter (uid i) i) c).Task) :
    ¬ (PointToPoint.localTasks (endpoints G diameter uid)
      (fun i => processTasks G diameter (uid i) i) c).Enabled job (s c) := by
  intro enabled
  exact quiet ⟨c,job⟩
    ((family_task_enabled_iff (PointToPoint.compatible (endpoints G diameter uid))
      (PointToPoint.localTasks (endpoints G diameter uid) (fun i => processTasks G diameter (uid i) i))
      s c job).mpr enabled)

private theorem quiet_queue_empty (quiet : ∀ task, ¬ (tasks G diameter uid).Enabled task s)
    (e : Edge) : queue s e = [] := by
  cases shape : queue s e with
  | nil => rfl
  | cons packet tail =>
    exfalso
    apply quiet_component quiet (.inr e) ()
    refine ⟨.receive e packet,tail,?_,?_⟩
    · simp [PointToPoint.localTasks,LabeledFIFO.deliveryTask,PointToPoint.port]
    · change (PointToPoint.fifo e : Automaton (List Packet) (Act Node Edge)).step (queue s e)
        (.receive e packet) tail
      simp [shape,LabeledFIFO.channel,PointToPoint.port,SerialFIFO.single,SerialFIFO.channel]

private theorem quiet_sent (ok : HistoryOK G diameter uid s)
    (quiet : ∀ task, ¬ (tasks G diameter uid).Enabled task s) {k : Nat} (before : k < diameter)
    (e : Edge) (haveValue : k ≤ nextRound (node s (G.source e))) : k < (node s (G.source e)).sent e := by
  let i := G.source e
  let toSend := (node s i).sent e
  by_contra! late
  have valid : toSend < nextRound (node s i)+1 := by
    exact Nat.lt_succ_of_le (Nat.le_trans late haveValue)
  have payload : (node s i).values[toSend]? = some (estimate G uid i toSend) := by
    rw [(ok.local_values i).2]
    exact prefix_index _ valid
  apply quiet_component quiet (.inl i) (.inl ⟨e,rfl⟩)
  refine ⟨.send e ⟨toSend,estimate G uid i toSend⟩,
    {node s i with sent := (Function.update (node s i).sent e (toSend+1))},?_,?_⟩
  · exact ⟨⟨e,rfl⟩,rfl,rfl⟩
  · exact ⟨rfl,ok.running i,Nat.lt_of_le_of_lt late before,rfl,payload,rfl⟩

private theorem quiet_ready_advances (ok : HistoryOK G diameter uid s)
    (quiet : ∀ task, ¬ (tasks G diameter uid).Enabled task s) (i : Node)
    (before : nextRound (node s i) < diameter)
    (ready : ∀ e ∈ inbound G i, hasRound (node s i) e) : False := by
  apply quiet_component quiet (.inl i) (.inr false)
  exact ⟨.internal i (), {node s i with values := (node s i).values ++ [nextValue G i (node s i)]},
    ⟨rfl,rfl⟩, rfl, ok.running i,before,ready,rfl⟩

theorem quiet_completes_rounds (ok : HistoryOK G diameter uid s)
    (quiet : ∀ task, ¬ (tasks G diameter uid).Enabled task s) (i : Node) :
    nextRound (node s i) = diameter := by
  have completed (k : Nat) (valid : k ≤ diameter) : ∀ j, k ≤ nextRound (node s j) := by
    induction k with
    | zero => exact fun _ => Nat.zero_le _
    | succ k ih =>
      have earlier := ih (by omega)
      intro j
      by_contra! pending
      have equal : nextRound (node s j) = k := Nat.le_antisymm (Nat.le_of_lt_succ pending) (earlier j)
      apply quiet_ready_advances ok quiet j (by omega)
      intro e member
      have destination : G.target e = j := by simpa [inbound] using member
      have sent := quiet_sent ok quiet (show k < diameter by omega) e (earlier (G.source e))
      have arrived := congrArg List.length (ok.sentShape e)
      rw [quiet_queue_empty quiet e,List.append_nil,prefix_length,destination] at arrived
      exact ok.hasRound_of_length destination (by rw [equal,arrived]; exact sent)
  exact Nat.le_antisymm (ok.local_values i).1 (completed diameter le_rfl i)

private theorem quiet_reported (ok : HistoryOK G diameter uid s)
    (quiet : ∀ task, ¬ (tasks G diameter uid).Enabled task s) (i : Node) :
    (node s i).announced = true := by
  cases was : (node s i).announced with
  | true => rfl
  | false =>
    exfalso
    apply quiet_component quiet (.inl i) (.inr true)
    exact ⟨.respond i (decide ((node s i).values.getLastD 0 = uid i)),
      {node s i with announced := true},⟨rfl,rfl⟩,
      rfl,ok.running i,was,quiet_completes_rounds ok quiet i,rfl,rfl⟩

omit [Fintype Node] in
private theorem announced_step {t : Config Node Edge} {a : Act Node Edge}
    (move : Move G diameter uid s a t) (i : Node) :
    (node t i).announced = (match a with
      | .respond j _ => if j = i then true else (node s i).announced
      | _ => (node s i).announced) := by
  by_cases here : actingNode G a = i
  · subst i
    have taken := acting_step move
    cases a <;> simp only [actingNode,localStep] at taken ⊢
    case invoke _ x => exact x.elim
    case respond => rw [taken.2.2.2.2.2]; simp
    case send => rw [taken.2.2.2.2.2]
    case internal => rw [taken.2.2.2.2]
    case stop => rw [taken.2]
    case receive e m =>
      rw [taken.2]
      unfold store
      split <;> rfl
  · rw [other_node move here]
    cases a <;> simp_all [actingNode]

omit [Fintype Node] in
private theorem reported_occurrence {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G diameter uid)) (i : Node) (k : Nat)
    (reported : (node (r.stateAt k) i).announced = true) :
    ∃ j < k, ∃ b t, r.events.get? j = some (.respond i b,t) := by
  induction k with
  | zero =>
    have initialNode : node (r.stateAt 0) i = initial (uid i) := run.1 (.inl i)
    rw [initialNode] at reported
    contradiction
  | succ k ih =>
    cases hit : r.events.get? k with
    | none =>
      obtain ⟨j,earlier,b,t,occurs⟩ := ih (by simpa [Path.stateAt,hit] using reported)
      exact ⟨j,by omega,b,t,occurs⟩
    | some event =>
      obtain ⟨a,t⟩ := event
      rw [Path.poststate hit,announced_step (run.2 _ _ _ hit) i] at reported
      cases a with
      | respond j b =>
        by_cases same : j = i
        · subst j
          exact ⟨k,by omega,b,t,hit⟩
        · obtain ⟨j,earlier,b,t,occurs⟩ := ih (by simpa [same] using reported)
          exact ⟨j,by omega,b,t,occurs⟩
      | _ =>
        obtain ⟨j,earlier,b,t,occurs⟩ := ih reported
        exact ⟨j,by omega,b,t,occurs⟩

omit [Fintype Node] in
private theorem announced_persists {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G diameter uid)) (i : Node) {j k : Nat}
    (past : j ≤ k) (was : (node (r.stateAt j) i).announced = true) :
    (node (r.stateAt k) i).announced = true := by
  induction past with
  | refl => exact was
  | @step k _ earlier =>
    cases hit : r.events.get? k with
    | none => simpa [Path.stateAt,hit] using earlier
    | some event =>
      obtain ⟨a,t⟩ := event
      rw [Path.poststate hit,announced_step (run.2 _ _ _ hit)]
      cases a <;> simp [earlier]

omit [Fintype Node] in
theorem report_once {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G diameter uid)) {i : Node} {j k : Nat}
    {a b : Bool} {s t : Config Node Edge}
    (first : r.events.get? j = some (.respond i a,s))
    (second : r.events.get? k = some (.respond i b,t)) : j = k := by
  have noLater {j k : Nat} {a b : Bool} {s t : Config Node Edge} (early : j < k)
      (first : r.events.get? j = some (.respond i a,s))
      (second : r.events.get? k = some (.respond i b,t)) : False := by
    have reported : (node (r.stateAt (j+1)) i).announced = true := by
      rw [Path.poststate first,announced_step (run.2 _ _ _ first)]
      simp
    have persists := announced_persists run i (Nat.succ_le_of_lt early) reported
    have enabled : (node (r.stateAt k) i).announced = false :=
      (acting_step (run.2 _ _ _ second)).2.2.1
    rw [persists] at enabled
    contradiction
  rcases lt_trichotomy j k with early | same | later
  · exact (noLater early first second).elim
  · exact same
  · exact (noLater later second first).elim

/-- On a fair stop-free execution, every process actually reports once, and
its report is positive exactly at the unique highest-identifier process. -/
theorem election_correct {r : Path (Config Node Edge) (Act Node Edge)}
    (fair : r.IsFairExecution (tasks G diameter uid)) (live : NoStops r)
    (distinct : Function.Injective uid) {top : Node} (maximum : ∀ i, uid i ≤ uid top)
    (covers : ∀ u v, Exposure (adjacent G) diameter u v) :
    ∀ i, ∃ j b t, r.events.get? j = some (.respond i b,t) ∧
      (b = true ↔ i = top) ∧
      ∀ k c q, r.events.get? k = some (.respond i c,q) → k = j := by
  obtain ⟨k,_,quiet⟩ := eventually_quiescent fair live
  intro i
  obtain ⟨j,_,b,t,report⟩ := reported_occurrence fair.1 i k
    (quiet_reported (history_ok fair.1 live k) quiet i)
  exact ⟨j,b,t,report,report_iff_maximum fair.1 live distinct maximum covers report,
    fun _ _ _ hit => report_once fair.1 hit report⟩

/-- The actual finite prefix bound is attained by every fair stop-free
execution. The last-round sends also finish when local reports race ahead. -/
theorem fair_send_total {r : Path (Config Node Edge) (Act Node Edge)}
    (fair : r.IsFairExecution (tasks G diameter uid)) (live : NoStops r) :
    ∃ k, PointToPoint.sendCount r k = Fintype.card Edge * diameter := by
  obtain ⟨k,_,quiet⟩ := eventually_quiescent fair live
  have ok := history_ok fair.1 live k
  obtain ⟨count,cap⟩ := send_cursor_accounting fair.1 k
  have all (e : Edge) : cursor G (r.stateAt k) e = diameter := by
    apply Nat.le_antisymm (cap e)
    cases eq : diameter with
    | zero => exact Nat.zero_le _
    | succ previous =>
      have complete := quiet_completes_rounds ok quiet (G.source e)
      have sent := quiet_sent ok quiet (show previous < diameter by omega) e (show previous ≤ _ by omega)
      exact Nat.succ_le_of_lt sent
  refine ⟨k,?_⟩
  rw [count]
  simp [all]

end DistributedAlgorithms.AsyncFloodMax
