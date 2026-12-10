import DistributedAlgorithms.IOA.AsyncGHSReportSnapshot

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Port]

omit [DecidableEq Port] in
private theorem relay_keeps_weight (s : State Port) : (relayReport s).bestWeight = s.bestWeight := by
  unfold relayReport
  split
  · split <;> rfl
  · rfl

omit [DecidableEq Port] in
private theorem probe_keeps_weight (ports : List Port) (w : Port → Nat) (s : State Port) :
    (probe ports w s).bestWeight = s.bestWeight := by
  unfold probe
  split
  · exact relay_keeps_weight _
  · rfl

private theorem wake_keeps_weight (ports : List Port) (w : Port → Nat) (s : State Port) :
    (wake ports w s).bestWeight = s.bestWeight := by
  unfold wake
  split
  · split <;> rfl
  · rfl

private theorem reject_keeps_weight (s : State Port) (p : Port) :
    (rejectBasic s p).bestWeight = s.bestWeight := by
  unfold rejectBasic
  split <;> rfl

private theorem follow_keeps_weight (s : State Port) : (followBest s).bestWeight = s.bestWeight := by
  unfold followBest
  split
  · rfl
  · split <;> rfl

private theorem dispatch_finite_weight_source (ports : List Port) (w : Port → Nat)
    (s : State Port) (p : Port) (m : Packet) {v : Nat}
    (best : (dispatch ports w s p m).bestWeight = some v) :
    s.bestWeight = some v ∨ (m = .accept ∧ w p = v) ∨ m = .report (some v) := by
  have woke := wake_keeps_weight ports w s
  cases m with
  | connect level =>
    left
    unfold dispatch receiveConnect at best
    dsimp only at best
    split at best
    · split at best
      · exact woke.symm.trans best
      · split at best <;> exact woke.symm.trans best
    · split at best <;> exact woke.symm.trans best
  | initiate level core mode =>
    unfold dispatch receiveInitiate at best
    dsimp only at best
    split at best
    · rw [probe_keeps_weight] at best
      cases best
    · cases best
  | test level core =>
    left
    unfold dispatch receiveTest at best
    dsimp only at best
    split at best
    · exact woke.symm.trans best
    · split at best
      · exact woke.symm.trans best
      · have kept := (reject_keeps_weight (wake ports w s) p).trans woke
        split at best
        · rw [probe_keeps_weight] at best
          exact kept.symm.trans best
        · exact kept.symm.trans best
  | accept =>
    rw [dispatch,relay_keeps_weight] at best
    unfold updateBest at best
    split at best
    · exact Or.inr (Or.inl ⟨rfl,Option.some.inj best⟩)
    · exact Or.inl best
  | reject =>
    rw [dispatch,probe_keeps_weight,reject_keeps_weight] at best
    exact Or.inl best
  | report received =>
    unfold dispatch receiveReport at best
    dsimp only at best
    split at best
    · rw [relay_keeps_weight] at best
      unfold updateBest at best
      split at best
      · exact Or.inr (Or.inr (congrArg Packet.report best))
      · exact Or.inl best
    · split at best
      · exact Or.inl best
      · split at best
        · rw [follow_keeps_weight] at best
          exact Or.inl best
        · split at best <;> exact Or.inl best
  | changeRoot =>
    rw [dispatch,follow_keeps_weight] at best
    exact Or.inl best

private theorem changed_finite_weight_has_service {G : Links Node Port} {i : Node}
    {s t : State Port} {a : Action Node Port} {v : Nat}
    (step : localStep G i s a t) (value : t.bestWeight = some v)
    (changed : s.bestWeight ≠ some v) :
    ∃ p m tail, a = .internal i () ∧ s.inbox = (p,m) :: tail ∧
      ((m = .accept ∧ G.weight p = v) ∨ m = .report (some v)) := by
  cases a with
  | respond _ x => exact x.elim
  | invoke j x =>
    cases x
    obtain ⟨_,rfl⟩ := step
    unfold wakeInput at value
    split at value
    · exact (changed value).elim
    · rw [wake_keeps_weight] at value
      exact (changed value).elim
  | stop | receive =>
    obtain ⟨_,rfl⟩ := step
    exact (changed value).elim
  | send =>
    obtain ⟨_,_,_,_,rfl⟩ := step
    exact (changed value).elim
  | internal j x =>
    cases x
    obtain ⟨rfl,_,_,_,_,rfl⟩ := step
    cases head : s.inbox with
    | nil =>
      simp only [handle,head] at value
      exact (changed value).elim
    | cons entry tail =>
      obtain ⟨p,m⟩ := entry
      simp only [handle,head] at value
      have origin := dispatch_finite_weight_source (G.incident j) G.weight
        {s with inbox := tail} p m value
      exact ⟨p,m,tail,rfl,rfl,origin.resolve_left changed⟩

variable [DecidableEq Node]

/-- An actual parent pointer certifies an initiated edge from the
parent into the process. Either orientation is traversable in the
graph of Branch marks. -/
theorem parent_is_branch_reachable (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks)) {n i p}
    (parent : (r.stateAt n (.inl i)).parent = some p) :
    (BranchGraph W (r.stateAt n)).Reachable (W.target p) i := by
  obtain ⟨j,before,_,level,core,mode,tail,_,head⟩ :=
    parent_port_has_earlier_initiate run n parent
  obtain ⟨owner,d,delivered,t,receive⟩ :=
    inbox_packet_has_receive run j (head ▸ List.mem_cons_self ..)
  obtain ⟨a,sentBefore,u,send,_⟩ := receive_has_wire_residence run receive
  have edge : InitiatedEdge W.toLinks r n (W.target p) i :=
    ⟨W.reverse p,W.source_reverse p,(W.target_reverse p).trans owner,
      a,sentBefore.trans (delivered.trans before),level,core,mode,u,send⟩
  exact (initiated_edge_in_branch_graph W run edge).reachable

/-- Any finite stored minimum comes from an actual Accept service at a
vertex in the current Branch component, possibly through a strictly
earlier chain of Report sends. -/
theorem finite_best_weight_traces_to_accepted_probe (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks)) {n i v}
    (best : (r.stateAt n (.inl i)).bestWeight = some v) :
    ∃ j < n, ∃ x p t tail,
      r.events.get? j = some (.internal x (),t) ∧
      (r.stateAt j (.inl x)).inbox = (p,.accept) :: tail ∧
      W.weight p = v ∧ Nonempty (AcceptExchange W.toLinks r j x p) ∧
      (BranchGraph W (r.stateAt n)).Reachable i x := by
  induction n using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    cases n with
    | zero =>
      have init : r.start (.inl i) = initial := run.1 (.inl i)
      simp [Path.stateAt,init,initial] at best
    | succ k =>
      have reuse {j x} (before : j < k+1) (old : (r.stateAt j (.inl x)).bestWeight = some v) :=
        ih j before old
      by_cases old : (r.stateAt k (.inl i)).bestWeight = some v
      · obtain ⟨j,before,x,p,t,tail,event,head,weight,exchange,path⟩ := reuse (Nat.lt_succ_self k) old
        exact ⟨j,before.trans (Nat.lt_succ_self k),x,p,t,tail,event,head,weight,exchange,
          path.mono (branch_graph_mono W run.2 (Nat.le_succ k))⟩
      · cases event : r.events.get? k with
        | none => exact (old (by simpa only [Path.stateAt,event] using best)).elim
        | some hit =>
          obtain ⟨a,t⟩ := hit
          have updated : (t (.inl i)).bestWeight = some v := by
            simpa only [Path.stateAt,event] using best
          have part : Participates (process W.toLinks i) (r.stateAt k (.inl i)) a (t (.inl i)) :=
            (run.2 k a t event).2 (.inl i)
          unfold Participates at part
          split at part
          · exact (old (part ▸ updated)).elim
          · obtain ⟨p,m,tail,rfl,head,origin⟩ := changed_finite_weight_has_service part updated old
            rcases origin with ⟨rfl,weight⟩ | rfl
            · exact ⟨k,Nat.lt_succ_self k,i,p,t,tail,event,head,weight,
                buffered_accept_has_exchange run k (head ▸ List.mem_cons_self ..), SimpleGraph.Reachable.refl _⟩
            · obtain ⟨owner,j,d,_,_,earlier,delivered,_,_,weight,_,_,_,parent⟩ :=
                buffered_report_has_sender_snapshot run (head ▸ List.mem_cons_self ..)
              have jBefore := (earlier.trans delivered).trans (Nat.lt_succ_self k)
              obtain ⟨a,before,x,q,u,rest,service,acceptHead,tag,exchange,path⟩ := reuse jBefore weight
              have parent' : (r.stateAt j (.inl (W.source (W.reverse p)))).parent =
                  some (W.reverse p) := by
                rw [W.source_reverse]
                exact parent
              have joined := parent_is_branch_reachable W run parent'
              have parentPath : (BranchGraph W (r.stateAt j)).Reachable i (W.target p) := by
                simpa only [W.target_reverse,W.source_reverse,owner] using joined
              exact ⟨a,before.trans jBefore,x,q,u,rest,service,acceptHead,tag,exchange,
                (parentPath.trans path).mono (branch_graph_mono W run.2 jBefore.le)⟩


/-- Only an Initiate installation can increase the stored minimum. -/
private theorem dispatch_weight_nonincreasing_or_install
    (ports : List Port) (w : Port → Nat) (s : State Port) (p : Port) (m : Packet) :
    candidateWeight (dispatch ports w s p m).bestWeight ≤ candidateWeight s.bestWeight ∨
      ∃ level core mode, m = .initiate level core mode := by
  have woke := wake_keeps_weight ports w s
  cases m with
  | connect level =>
    left
    unfold dispatch receiveConnect
    dsimp only
    split
    · split
      · simp only [select,woke,le_refl]
      · split <;> simpa only [emit,select,woke] using le_rfl
    · split
      · rw [defer,woke]
      · rw [emit,woke]
  | initiate level core mode =>
    exact Or.inr ⟨level,core,mode,rfl⟩
  | test level core =>
    left
    unfold dispatch receiveTest
    dsimp only
    split
    · rw [defer,woke]
    · split
      · rw [emit,woke]
      · have kept := (reject_keeps_weight (wake ports w s) p).trans woke
        split
        · rw [probe_keeps_weight,kept]
        · rw [emit,kept]
  | accept =>
    left
    rw [dispatch,relay_keeps_weight,update_best_minimum]
    exact min_le_left _ _
  | reject =>
    left
    rw [dispatch,probe_keeps_weight,reject_keeps_weight]
  | report received =>
    left
    unfold dispatch receiveReport
    dsimp only
    split
    · rw [relay_keeps_weight,update_best_minimum]
      exact min_le_left _ _
    · split
      · exact le_rfl
      · split
        · rw [follow_keeps_weight]
        · split <;> exact le_rfl
  | changeRoot =>
    left
    rw [dispatch,follow_keeps_weight]

omit [DecidableEq Node] in
/-- A strictly increased candidate weight in a local transition requires
a real Initiate service, at the inbox head. -/
private theorem local_weight_nonincreasing_or_install {G : Links Node Port}
    {s t : State Port} {i : Node} {a : Action Node Port}
    (step : localStep G i s a t) :
    candidateWeight t.bestWeight ≤ candidateWeight s.bestWeight ∨
      ∃ p level core mode tail, a = .internal i () ∧
        s.inbox = (p,.initiate level core mode) :: tail := by
  cases a with
  | respond _ x => exact x.elim
  | invoke j x =>
    cases x
    obtain ⟨_,rfl⟩ := step
    unfold wakeInput
    split
    · exact Or.inl le_rfl
    · exact Or.inl (by rw [wake_keeps_weight])
  | stop | receive =>
    obtain ⟨_,rfl⟩ := step
    exact Or.inl le_rfl
  | send =>
    obtain ⟨_,_,_,_,rfl⟩ := step
    exact Or.inl le_rfl
  | internal j x =>
    cases x
    obtain ⟨rfl,_,_,_,_,rfl⟩ := step
    cases head : s.inbox with
    | nil => exact Or.inl (by simp only [handle,head,le_refl])
    | cons entry tail =>
      obtain ⟨p,m⟩ := entry
      have classified := dispatch_weight_nonincreasing_or_install
        (G.incident j) G.weight {s with inbox := tail} p m
      rcases classified with bound | ⟨level,core,mode,rfl⟩
      · exact Or.inl (by simpa only [handle,head] using bound)
      · exact Or.inr ⟨p,level,core,mode,tail,rfl,rfl⟩

/-- At a process that services no Initiate in the indicated interval,
the finite candidate can only improve between the endpoint states. -/
theorem local_minimum_persists_without_installation {G : Links Node Port}
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.Legal (network G)) {i a b} (ordered : a ≤ b)
    (stable : ∀ j, a ≤ j → j < b → ∀ t p level core mode tail,
      r.events.get? j = some (.internal i (),t) →
      (r.stateAt j (.inl i)).inbox ≠ (p,.initiate level core mode) :: tail) :
    candidateWeight (r.stateAt b (.inl i)).bestWeight ≤
      candidateWeight (r.stateAt a (.inl i)).bestWeight := by
  induction ordered with
  | refl => exact le_rfl
  | @step k earlier ih =>
    have old := ih (fun j start finish => stable j start (finish.trans (Nat.lt_succ_self k)))
    cases event : r.events.get? k with
    | none => simpa only [Path.stateAt,event] using old
    | some hit =>
      obtain ⟨action,t⟩ := hit
      have part : Participates (process G i) (r.stateAt k (.inl i)) action (t (.inl i)) :=
        (run k action t event).2 (.inl i)
      unfold Participates at part
      have decreased : candidateWeight (t (.inl i)).bestWeight ≤
          candidateWeight (r.stateAt k (.inl i)).bestWeight := by
        split at part
        · rw [part]
        · rcases local_weight_nonincreasing_or_install part with bound | ⟨p,l,f,m,tail,rfl,head⟩
          · exact bound
          · exact (stable k earlier (Nat.lt_succ_self k) t p l f m tail event head).elim
      simpa only [Path.stateAt,event] using decreased.trans old



end DistributedAlgorithms.GHS.Protocol

