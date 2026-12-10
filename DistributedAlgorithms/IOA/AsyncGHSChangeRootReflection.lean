import DistributedAlgorithms.IOA.AsyncGHSRoutingCharge
import DistributedAlgorithms.IOA.AsyncGHSConnectFair
import DistributedAlgorithms.IOA.AsyncGHSBranchParentCompletion

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}
variable [Countable Node] [Countable Port]

/-- A physical ChangeRoot on a wire is reflected when the target
continues to select the reverse Branch port while remaining live
and available to handle its inbox. -/
theorem fair_changeRoot_reflects_from_stable_reverse
    (fair : r.IsFairExecution (tasks G)) {a p t}
    (sent : r.events.get? a = some (.send p .changeRoot,t))
    (selected : ∀ h ≥ a, (r.stateAt h (.inl (G.target p))).bestHop = some (G.reverse p) ∧
      HasBranch (r.stateAt h) (G.target p) (G.reverse p))
    (live : ∀ h ≥ a, (r.stateAt h (.inl (G.target p))).stopped = false)
    (active : ∀ h ≥ a, (r.stateAt h (.inl (G.target p))).phase ≠ .halted) :
    ∃ b > a, ∃ u, r.events.get? b = some (.send (G.reverse p) .changeRoot,u) := by
  obtain ⟨d,ad,u,received,_⟩ :=
    PointToPoint.network_send_eventually_received (endpoints G) (processTasks G) r p fair sent
  let i := G.target p
  let before := (r.stateAt d (.inl i)).inbox
  have part : Participates (process G i) (r.stateAt d (.inl i))
      (.receive p .changeRoot) (u (.inl i)) := (fair.1.2 _ _ _ received).2 (.inl i)
  have localDelivery : localStep G i (r.stateAt d (.inl i))
      (.receive p .changeRoot) (u (.inl i)) := by
    simpa [Participates,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener,i] using part
  have stateAfterDelivery : r.stateAt (d+1) = u := by simp only [Path.stateAt,received]
  have queued : (r.stateAt (d+1) (.inl i)).inbox[before.length]? =
      some (G.reverse p,.changeRoot) := by
    rw [stateAfterDelivery,localDelivery.2]
    change (before ++ [(G.reverse p,Packet.changeRoot)])[before.length]? = _
    simp
  have activeSinceDelivery : a ≤ d+1 := ad.le.trans (Nat.le_succ d)
  have awake (h : Nat) (earlier : a ≤ h) : (r.stateAt h (.inl i)).phase ≠ .asleep := by
    intro asleep
    have basic := (sleeping_quiet_at fair.1 h i asleep).2.2 (G.reverse p)
    have branch : (r.stateAt h (.inl i)).status (G.reverse p) = .branch := (selected h earlier).2
    exact Status.noConfusion (basic.symm.trans branch)
  obtain ⟨j,after,z,tail,handler,head,_⟩ := fair_buffered_occurrence_eventually_serviced fair
    queued (fun h next => live h (activeSinceDelivery.trans next))
    (fun h next => awake h (activeSinceDelivery.trans next))
    (fun h next => active h (activeSinceDelivery.trans next))
  obtain ⟨best,branch⟩ := selected j (activeSinceDelivery.trans after)
  have best' : (r.stateAt j (.inl i)).bestHop = some (G.reverse p) := best
  have branch' : (r.stateAt j (.inl i)).status (G.reverse p) = .branch := branch
  have afterService : r.stateAt (j+1) = z := by simp only [Path.stateAt,handler]
  have staged : (G.reverse p,Packet.changeRoot) ∈ (r.stateAt (j+1) (.inl i)).outbox := by
    rw [afterService,service_head_effect fair.1.2 handler head]
    simp [dispatch,followBest,best',branch',emit]
  obtain ⟨finish,flush⟩ := fair_live_outbox_flush fair (i := i) (first := j+1)
    (fun h start => live h ((activeSinceDelivery.trans after).trans ((Nat.le_succ j).trans start)))
  obtain ⟨b,jb,w,reflected,_⟩ := flush.member_sent_and_received staged
  exact ⟨b,(ad.trans_le (Nat.le_succ d)).trans_le (after.trans ((Nat.le_succ j).trans jb)),w,reflected⟩

/-- Once an actual ChangeRoot enters a mutually selected Branch
edge on a live, awake, nonhalted stable suffix, the two-way route
continues at arbitrarily late physical indices. -/
theorem fair_seeded_mutual_best_has_unbounded_reflections
    (fair : r.IsFairExecution (tasks G)) {boundary p a t}
    (sent : r.events.get? a = some (.send p .changeRoot,t))
    (started : boundary ≤ a)
    (selectedBoth : ∀ h ≥ boundary, MutualBranchBest G (r.stateAt h) p)
    (live : ∀ h ≥ boundary, ∀ i, i = G.source p ∨ i = G.target p →
      (r.stateAt h (.inl i)).stopped = false)
    (active : ∀ h ≥ boundary, ∀ i, i = G.source p ∨ i = G.target p →
      (r.stateAt h (.inl i)).phase ≠ .halted) :
    UnboundedChangeRootOn r p ∧ UnboundedChangeRootOn r (G.reverse p) := by
  have reverseFrom {k u} (send : r.events.get? k = some (.send p .changeRoot,u)) (bound : boundary ≤ k) :
      ∃ j > k, ∃ z, r.events.get? j = some (.send (G.reverse p) .changeRoot,z) := by
    apply fair_changeRoot_reflects_from_stable_reverse fair send
    · intro h after
      have both := (selectedBoth h (bound.trans after)).2.2
      exact Eq.mp (congrArg (fun i => (r.stateAt h (.inl i)).bestHop = some (G.reverse p) ∧
        HasBranch (r.stateAt h) i (G.reverse p)) (G.source_reverse p)) both
    · exact fun h after => live h (bound.trans after) _ (Or.inr rfl)
    · exact fun h after => active h (bound.trans after) _ (Or.inr rfl)
  have forwardFrom {k u} (send : r.events.get? k = some (.send (G.reverse p) .changeRoot,u))
      (bound : boundary ≤ k) : ∃ j > k, ∃ z, r.events.get? j = some (.send p .changeRoot,z) := by
    have reflected := fair_changeRoot_reflects_from_stable_reverse fair send
      (fun h after => by
        have both := selectedBoth h (bound.trans after)
        rw [G.reverse_reverse]
        exact Eq.mp (congrArg (fun i => (r.stateAt h (.inl i)).bestHop = some p ∧
          HasBranch (r.stateAt h) i p) (G.target_reverse p).symm) ⟨both.1,both.2.1⟩)
      (fun h after => live h (bound.trans after) _ (Or.inl (G.target_reverse p)))
      (fun h after => active h (bound.trans after) _ (Or.inl (G.target_reverse p)))
    simpa only [G.reverse_reverse] using reflected
  have arbitrarilyLate (k : Nat) :
      ∃ j ≥ k, boundary ≤ j ∧ ∃ u, r.events.get? j = some (.send p .changeRoot,u) := by
    induction k with
    | zero => exact ⟨a,Nat.zero_le _,started,t,sent⟩
    | succ k ih =>
      obtain ⟨j,kj,after,u,send⟩ := ih
      obtain ⟨h,jh,z,back⟩ := reverseFrom send after
      obtain ⟨l,hl,v,forward⟩ := forwardFrom back (after.trans jh.le)
      exact ⟨l,kj.trans_lt (jh.trans hl),after.trans (jh.trans hl).le,v,forward⟩
  refine ⟨?_,?_⟩
  · intro k
    obtain ⟨j,after,_,u,send⟩ := arbitrarilyLate k
    exact ⟨j,after,u,send⟩
  · intro k
    obtain ⟨j,after,bound,u,send⟩ := arbitrarilyLate k
    obtain ⟨h,later,z,back⟩ := reverseFrom send bound
    exact ⟨h,after.trans later.le,z,back⟩

/-- The exact obstruction to global physical quietness in a live
fair Branch-forest run is an actual ChangeRoot entering a stable
mutual selection whose endpoints remain available. -/
theorem branch_forest_quiet_iff_no_seeded_mutual_route [Finite Node] [Finite Port]
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    (fair : r.IsFairExecution (tasks W.toLinks))
    (live : ∀ h i, (r.stateAt h (.inl i)).stopped = false)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    (forest : ∀ h, (BranchGraph W (r.stateAt h)).IsAcyclic) :
    (∃ cutoff, (∀ h ≥ cutoff, ∀ p m t, r.events.get? h ≠ some (.send p m,t)) ∧
      (∀ h ≥ cutoff, ∀ p m t, r.events.get? h ≠ some (.receive p m,t))) ↔
    ¬ ∃ b a p t, b ≤ a ∧ r.events.get? a = some (.send p .changeRoot,t) ∧
      (∀ h ≥ b, MutualBranchBest W.toLinks (r.stateAt h) p) ∧
      (∀ h ≥ b, ∀ i, i = W.source p ∨ i = W.target p →
        (r.stateAt h (.inl i)).phase ≠ .halted) := by
  constructor
  · rintro ⟨cutoff,noSend,_⟩ ⟨b,a,p,t,ba,sent,selected,active⟩
    have reflected := fair_seeded_mutual_best_has_unbounded_reflections
      fair sent ba selected (fun h _ i _ => live h i) active
    obtain ⟨h,after,u,sentLater⟩ := reflected.1 cutoff
    exact noSend h after p .changeRoot u sentLater
  · intro absent
    rcases branch_forest_all_traffic_finite_or_reciprocal W fair live onePort forest with quiet |
      ⟨_,p,_,forward,backward⟩
    · exact quiet
    · obtain ⟨b,best,status⟩ := branch_forest_stable_routing W fair live onePort forest
      obtain ⟨a,ba,t,one⟩ := forward b
      obtain ⟨k,bk,u,two⟩ := backward b
      have stableBest (h : Nat) (after : b ≤ h) (i : Node) := (best h after i).1
      have atStart := opposite_changeRoot_sends_expose_stable_mutual_best fair.1
        one two ba bk stableBest status
      have selected (h : Nat) (after : b ≤ h) : MutualBranchBest W.toLinks (r.stateAt h) p := by
        unfold MutualBranchBest HasBranch at atStart ⊢
        rw [stableBest h after,status h after,stableBest h after,status h after]
        exact atStart
      have active (h : Nat) (i : Node) (endpoint : i = W.source p ∨ i = W.target p) :
          (r.stateAt h (.inl i)).phase ≠ .halted := by
        rcases endpoint with left | right
        · exact left.symm ▸ unbounded_changeRoot_sender_never_halted fair live forward h
        · have phase := unbounded_changeRoot_sender_never_halted fair live backward h
          exact (right.trans (W.source_reverse p).symm).symm ▸ phase
      exact (absent ⟨b,a,p,t,ba,one,selected,fun h _ i endpoint => active h i endpoint⟩).elim


end DistributedAlgorithms.GHS.Protocol

