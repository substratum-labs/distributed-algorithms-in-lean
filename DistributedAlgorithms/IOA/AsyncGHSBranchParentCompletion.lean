import DistributedAlgorithms.IOA.AsyncGHSParentOrientation
import DistributedAlgorithms.IOA.AsyncGHSBranchTraffic

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}
variable [Countable Node] [Countable Port]

/-- If the source of a port newly marks it Branch and the other end
is Branch by the resulting state, the staged control eventually
causes an actual installation at one of the two endpoints. -/
theorem fair_new_bilateral_branch_has_later_installation
    (fair : r.IsFairExecution (tasks G)) {n e}
    (old : ¬ HasBranch (r.stateAt n) (G.source e) e)
    (marked : HasBranch (r.stateAt (n+1)) (G.source e) e)
    (other : HasBranch (r.stateAt (n+1)) (G.target e) (G.reverse e))
    (live : ∀ h i, (r.stateAt h (.inl i)).stopped = false)
    (active : ∀ h ≥ n+1, ∀ i ∈ [G.source e,G.target e],
      (r.stateAt h (.inl i)).phase ≠ .halted) :
    ∃ j ≥ n+1, ∃ p, InstallsOn r (G.source e) j p ∨ InstallsOn r (G.target e) j p := by
  cases event : r.events.get? n with
  | none => exact (old (by simpa only [Path.stateAt,event] using marked)).elim
  | some step =>
    obtain ⟨a,t⟩ := step
    have next : r.stateAt (n+1) = t := by simp only [Path.stateAt,event]
    obtain ⟨packet,control,queued⟩ := new_branch_stages_control fair.1 event old (next ▸ marked)
    obtain ⟨finish,flush⟩ := fair_live_outbox_flush fair (first := n+1)
      (i := G.source e) (fun h _ => live h _)
    obtain ⟨s,after,u,sent,d,later,v,delivered,ordinal⟩ :=
      flush.member_sent_and_received (next.symm ▸ queued)
    cases packet with
    | connect l =>
      have ready : (r.stateAt (n+1) (.inl (G.target e))).status (G.reverse e) ≠ .basic :=
        fun basic => Status.noConfusion (other.symm.trans basic)
      obtain ⟨d,later,t,delivery,ordinal,j,served,u,tail,event,head,
        out,emitted,inc,core,mode,w,reply,origin,back,returned,received,hit,replyOrdinal,
        k,installedAfter,t',rest,notice,front,_⟩ :=
        fair_sent_connect_installs_reply fair sent ready (fun h _ => live h _)
          (fun h late => active h late _ (by simp))
          (fun h _ => live h _)
          (fun h late => active h (after.trans late.le) _ (by simp))
      have past : n+1 ≤ k := after.trans
        (later.trans (served.trans (emitted.trans (returned.trans installedAfter)))).le
      exact ⟨k,past,e,Or.inl ⟨t',inc,core,mode,rest,notice,front⟩⟩
    | initiate l f mode =>
      have awake (h : Nat) (late : d < h) :
          (r.stateAt h (.inl (G.target e))).phase ≠ .asleep := by
        intro sleeping
        have branch := branch_persists fair.1.2 (after.trans (later.trans late).le) other
        have basic := (sleeping_quiet_at fair.1 h (G.target e) sleeping).2.2 (G.reverse e)
        exact Status.noConfusion (branch.symm.trans basic)
      obtain ⟨j,served,t,tail,event,head,_⟩ := fair_received_initiate_installs fair delivered
        (fun h _ => live h _) awake
        (fun h late => active h (after.trans (later.trans late).le) _ (by simp))
      exact ⟨j,after.trans (later.trans served).le,G.reverse e,Or.inr ⟨t,l,f,mode,tail,event,head⟩⟩
    | test | accept | reject | report | changeRoot => exact False.elim control

/-- In a live fair run, any bilateral Branch edge whose endpoints
remain nonhalted has an installed parent orientation at the global
installation cutoff. Its first bilateral marking supplies the seed
without imposing any additional event on the run. -/
theorem stable_bilateral_branch_has_parent
    (fair : r.IsFairExecution (tasks G)) {b e}
    (left : HasBranch (r.stateAt b) (G.source e) e)
    (right : HasBranch (r.stateAt b) (G.target e) (G.reverse e))
    (live : ∀ h i, (r.stateAt h (.inl i)).stopped = false)
    (active : ∀ h, ∀ i ∈ [G.source e,G.target e],
      (r.stateAt h (.inl i)).phase ≠ .halted)
    (noInstall : ∀ i n, b ≤ n → NoInstallation r i b n) :
    (r.stateAt b (.inl (G.source e))).parent = some e ∨
      (r.stateAt b (.inl (G.target e))).parent = some (G.reverse e) := by
  classical
  let both (h : Nat) := HasBranch (r.stateAt h) (G.source e) e ∧
    HasBranch (r.stateAt h) (G.target e) (G.reverse e)
  have existsBoth : ∃ h, both h := ⟨b,left,right⟩
  have firstBoth : both (Nat.find existsBoth) := Nat.find_spec existsBoth
  have afterZero : Nat.find existsBoth ≠ 0 := by
    intro zero
    have init : r.start (.inl (G.source e)) = initial := fair.1.1 (.inl (G.source e))
    have marked := (show both 0 from zero ▸ firstBoth).1
    exact Status.noConfusion (by simpa only [HasBranch,Path.stateAt,init,initial] using marked)
  obtain ⟨n,first⟩ := Nat.exists_eq_succ_of_ne_zero afterZero
  have found : both (n+1) := by
    rw [first] at firstBoth
    exact firstBoth
  have notBefore : ¬ both n := by
    intro early
    have lower := Nat.find_min' existsBoth early
    omega
  have seed : ∃ j ≥ n+1, ∃ p, InstallsOn r (G.source e) j p ∨ InstallsOn r (G.target e) j p := by
    by_cases old : HasBranch (r.stateAt n) (G.source e) e
    · have oldReverse : ¬ HasBranch (r.stateAt n) (G.source (G.reverse e)) (G.reverse e) := by
        intro reverseMark
        rw [G.source_reverse e] at reverseMark
        exact notBefore ⟨old,reverseMark⟩
      have sourceMark : HasBranch (r.stateAt (n+1)) (G.source (G.reverse e)) (G.reverse e) :=
        (G.source_reverse e).symm ▸ found.2
      have targetMark : HasBranch (r.stateAt (n+1)) (G.target (G.reverse e)) (G.reverse (G.reverse e)) := by
        rw [G.target_reverse e,G.reverse_reverse e]
        exact found.1
      obtain ⟨j,after,p,installed | installed⟩ := fair_new_bilateral_branch_has_later_installation
        fair oldReverse sourceMark targetMark live (fun h _ i member => active h i (by
          rw [G.source_reverse e,G.target_reverse e] at member
          simp only [List.mem_cons,List.not_mem_nil,or_false] at member ⊢
          exact member.symm))
      · exact ⟨j,after,p,Or.inr (G.source_reverse e ▸ installed)⟩
      · exact ⟨j,after,p,Or.inl (G.target_reverse e ▸ installed)⟩
    · exact fair_new_bilateral_branch_has_later_installation fair old found.1 found.2 live
        (fun h _ => active h)
  exact stable_branch_pair_has_parent_after_installation fair found.1 found.2 seed live
    (fun h _ => active h) noInstall

omit [DecidableEq Node] [Countable Node] [Countable Port] in
private theorem local_halted_preserved {i : Node} {s t : State Port} {a : Action Node Port}
    (move : localStep G i s a t) (halted : s.phase = .halted) : t.phase = .halted := by
  cases a with
  | respond _ x => exact x.elim
  | invoke j x =>
    cases x
    obtain ⟨_,rfl⟩ := move
    unfold wakeInput
    split
    · exact halted
    · simp [wake,halted]
  | stop | receive =>
    obtain ⟨_,rfl⟩ := move
    exact halted
  | send =>
    obtain ⟨_,_,_,_,rfl⟩ := move
    exact halted
  | internal j x =>
    cases x
    exact (move.2.2.1 halted).elim

omit [Countable Node] [Countable Port] in
theorem halted_phase_persists (run : r.IsExecution (network G)) {i a b}
    (before : a ≤ b) (halted : (r.stateAt a (.inl i)).phase = .halted) :
    (r.stateAt b (.inl i)).phase = .halted := by
  induction before with
  | refl => exact halted
  | @step n before ih =>
    cases event : r.events.get? n with
    | none => simpa only [Path.stateAt,event] using ih
    | some step =>
      obtain ⟨act,t⟩ := step
      have part := (run.2 n act t event).2 (.inl i)
      have after : r.stateAt (n+1) = t := by simp only [Path.stateAt,event]
      rw [after]
      unfold Participates at part
      split at part
      · rw [part]
        exact ih
      · exact local_halted_preserved part ih

/-- A live sender with arbitrarily late physical ChangeRoot sends
cannot ever have halted. An empty outbox after the hypothetical
halt rules out all subsequent sends whose stage preceded the halt. -/
theorem unbounded_changeRoot_sender_never_halted
    (fair : r.IsFairExecution (tasks G)) {e}
    (live : ∀ h i, (r.stateAt h (.inl i)).stopped = false)
    (unbounded : UnboundedChangeRootOn r e) (start : Nat) :
    (r.stateAt start (.inl (G.source e))).phase ≠ .halted := by
  intro halted
  obtain ⟨endAt,flush⟩ := fair_live_outbox_flush fair (i := G.source e) (first := start)
    (fun h _ => live h _)
  obtain ⟨after,empty⟩ := flush.empty_at_end
  obtain ⟨n,late,t,sent⟩ := unbounded endAt
  obtain ⟨j,prior,u,p,m,tail,service,head,best,marked,cause,window⟩ :=
    sent_changeRoot_has_staging_window fair.1 sent
  by_cases old : j < endAt
  · have queued := window endAt old late
    rw [empty] at queued
    exact (List.not_mem_nil queued)
  · have wasHalted := halted_phase_persists fair.1 (after.trans (Nat.le_of_not_gt old)) halted
    have part : Participates (process G (G.source e)) (r.stateAt j (.inl (G.source e)))
        (.internal (G.source e) ()) (u (.inl (G.source e))) := (fair.1.2 _ _ _ service).2 (.inl (G.source e))
    have move : localStep G (G.source e) (r.stateAt j (.inl (G.source e)))
        (.internal (G.source e) ()) (u (.inl (G.source e))) := by
      simpa [Participates,process,PointToPoint.role,PointToPoint.control] using part
    exact move.2.2.1 wasHalted

/-- In a live fair Branch forest, arbitrarily late reciprocal routing
requires a direct Accept on a parent port at one endpoint in the
stable routing snapshot. All earlier Report-origin alternatives are
therefore excluded at that endpoint. -/
theorem reciprocal_changeRoot_forces_parent_accept [Finite Node] [Finite Port]
    (W : WeightedLinks Node Port) (fair : r.IsFairExecution (tasks W.toLinks))
    (live : ∀ h i, (r.stateAt h (.inl i)).stopped = false)
    (onePort : ∀ {q p}, W.source q = W.source p → W.target q = W.target p → q = p)
    (forest : ∀ n, (BranchGraph W (r.stateAt n)).IsAcyclic)
    {e} (forward : UnboundedChangeRootOn r e)
    (backward : UnboundedChangeRootOn r (W.reverse e)) :
    ∃ b q, (q = e ∨ q = W.reverse e) ∧ MutualBranchBest W.toLinks (r.stateAt b) e ∧
      (r.stateAt b (.inl (W.source q))).parent = some q ∧
      ∃ j < b, Nonempty (AcceptExchange W.toLinks r j (W.source q) q) ∧
        (r.stateAt b (.inl (W.source q))).bestWeight = some (W.weight q) := by
  obtain ⟨first,_,_,noInstall,metadata⟩ := stable_control_suffix_of_branch_forest W fair live onePort forest
  obtain ⟨b,later,best⟩ := stable_candidate_suffix fair.1 noInstall
  have marks (k : Nat) (after : b ≤ k) (i : Node) (p : Port) :=
    ((metadata k (later.trans after) i).2.2.2 p).trans ((metadata b later i).2.2.2 p).symm
  obtain ⟨n,late,t,sent⟩ := forward b
  obtain ⟨m,after,u,reverseSent⟩ := backward b
  have selected := opposite_changeRoot_sends_expose_stable_mutual_best fair.1 sent reverseSent late after
    (fun k bound i => (best k bound i).1) marks
  have reverseTarget : HasBranch (r.stateAt b) (W.target e) (W.reverse e) := by
    have branch := selected.2.2.2
    rw [W.source_reverse e] at branch
    exact branch
  have active (h : Nat) (i : Node) (endpoint : i ∈ [W.source e,W.target e]) :
      (r.stateAt h (.inl i)).phase ≠ .halted := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at endpoint
    rcases endpoint with rfl | rfl
    · exact unbounded_changeRoot_sender_never_halted fair live forward h
    · have phase := unbounded_changeRoot_sender_never_halted fair live backward h
      rw [W.source_reverse e] at phase
      exact phase
  have stableInstall (i : Node) (n : Nat) (after : b ≤ n) : NoInstallation r i b n :=
    fun k begin endAt => noInstall i n (later.trans after) k (later.trans begin) endAt
  obtain ⟨q,edge,parent,accept⟩ := mutual_branch_best_with_parent_has_accept fair.1 selected
    (stable_bilateral_branch_has_parent fair selected.2.1 reverseTarget live active stableInstall)
  exact ⟨b,q,edge,selected,parent,accept⟩


end DistributedAlgorithms.GHS.Protocol

