import DistributedAlgorithms.IOA.AsyncGHSChangeRootFinite
import DistributedAlgorithms.IOA.AsyncGHSConnectFair

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- The actual service of an Initiate delivered on a given local port. -/
def InstallsOn (r : Path (Config Node Port) (Action Node Port))
    (i : Node) (n : Nat) (p : Port) : Prop :=
  ∃ t l f mode tail, r.events.get? n = some (.internal i (),t) ∧
    (r.stateAt n (.inl i)).inbox = (p,.initiate l f mode) :: tail

theorem InstallsOn.parent_at_next (run : r.IsExecution (network G))
    {i n p} (installed : InstallsOn r i n p) :
    (r.stateAt (n+1) (.inl i)).parent = some p := by
  obtain ⟨t,l,f,mode,tail,event,head⟩ := installed
  have next : r.stateAt (n+1) = t := by simp only [Path.stateAt,event]
  rw [next,service_head_effect run.2 event head]
  exact dispatch_initiate_sets_parent ..

omit [DecidableEq Port] in
private theorem probe_preserves_queued_packet (ports : List Port) (weight : Port → Nat)
    (s : State Port) {q : Port × Packet} (queued : q ∈ s.outbox) :
    q ∈ (probe ports weight s).outbox := by
  unfold probe
  split
  · unfold relayReport
    split
    · split
      · exact queued
      · exact List.mem_append_left _ queued
    · exact queued
  · exact List.mem_append_left _ queued

omit [DecidableEq Node] in
theorem dispatch_initiate_stages_branch
    {s : State Port} {p e : Port} {l f : Nat} {mode : Mode}
    (localPort : e ∈ G.incident (G.source e)) (different : e ≠ p)
    (marked : s.status e = .branch) :
    (e,Packet.initiate l f mode) ∈
      (dispatch (G.incident (G.source e)) G.weight s p (.initiate l f mode)).outbox := by
  change _ ∈ (receiveInitiate _ _ _ _ _ _ _).outbox
  unfold receiveInitiate
  dsimp only
  have member : e ∈ (G.incident (G.source e)).filter (fun q => q != p && s.status q == .branch) := by
    simpa [different,marked] using localPort
  have queued : (e,Packet.initiate l f mode) ∈
      s.outbox ++ ((G.incident (G.source e)).filter (fun q => q != p && s.status q == .branch)).map
        (fun q => (q,Packet.initiate l f mode)) :=
    List.mem_append_right _ (List.mem_map_of_mem member)
  split
  · exact probe_preserves_queued_packet _ _ _ queued
  · exact queued

/-- Installing an Initiate stages its exact tag on each other
incident Branch port. -/
theorem InstallsOn.stages_on_other_branch (run : r.IsExecution (network G))
    {n e p} (installed : InstallsOn r (G.source e) n p)
    (different : e ≠ p) (marked : HasBranch (r.stateAt n) (G.source e) e) :
    ∃ l f mode, (e,Packet.initiate l f mode) ∈ (r.stateAt (n+1) (.inl (G.source e))).outbox := by
  obtain ⟨t,l,f,mode,tail,event,head⟩ := installed
  have atPost : r.stateAt (n+1) = t := by simp only [Path.stateAt,event]
  refine ⟨l,f,mode,?_⟩
  rw [atPost,service_head_effect run.2 event head]
  exact dispatch_initiate_stages_branch (G := G) ((G.incident_exact _ _).mpr rfl) different marked

section Fair

variable [Countable Node] [Countable Port]

theorem fair_installation_forwards_on_other_branch (fair : r.IsFairExecution (tasks G))
    {n e p} (installed : InstallsOn r (G.source e) n p)
    (different : e ≠ p) (marked : HasBranch (r.stateAt n) (G.source e) e)
    (live : ∀ h i, (r.stateAt h (.inl i)).stopped = false)
    (active : ∀ h, n < h → (r.stateAt h (.inl (G.target e))).phase ≠ .halted)
    (targetBranch : HasBranch (r.stateAt n) (G.target e) (G.reverse e)) :
    ∃ k > n, InstallsOn r (G.target e) k (G.reverse e) := by
  obtain ⟨l,f,mode,staged⟩ := installed.stages_on_other_branch fair.1 different marked
  obtain ⟨finish,flush⟩ := fair_live_outbox_flush fair
    (i := G.source e) (first := n+1) (fun h _ => live h _)
  obtain ⟨s,before,u,sent,d,after,v,delivered,ordinal⟩ := flush.member_sent_and_received staged
  have afterStage : n < d := Nat.lt_of_succ_le before |>.trans after
  have awake (h : Nat) (late : d < h) :
      (r.stateAt h (.inl (G.target e))).phase ≠ .asleep := by
    have branch := branch_persists fair.1.2 (afterStage.trans late).le targetBranch
    intro sleeping
    have basic := (sleeping_quiet_at fair.1 h (G.target e) sleeping).2.2 (G.reverse e)
    exact Status.noConfusion (branch.symm.trans basic)
  obtain ⟨k,later,u,tail,event,head,_⟩ := fair_received_initiate_installs fair delivered
    (fun h _ => live h _) awake (fun h late => active h (afterStage.trans late))
  exact ⟨k,afterStage.trans later,u,l,f,mode,tail,event,head⟩

/-- After both marks are Branch, if either endpoint installs an
Initiate and both continue servicing messages, the final installed
orientation uses the shared edge at one endpoint. -/
theorem stable_branch_pair_has_parent_after_installation
    (fair : r.IsFairExecution (tasks G)) {e a b}
    (sourceBranch : HasBranch (r.stateAt a) (G.source e) e)
    (targetBranch : HasBranch (r.stateAt a) (G.target e) (G.reverse e))
    (seed : ∃ j ≥ a, ∃ p, InstallsOn r (G.source e) j p ∨ InstallsOn r (G.target e) j p)
    (live : ∀ h i, (r.stateAt h (.inl i)).stopped = false)
    (active : ∀ h ≥ a, ∀ i ∈ [G.source e,G.target e],
      (r.stateAt h (.inl i)).phase ≠ .halted)
    (noInstall : ∀ i n, b ≤ n → NoInstallation r i b n) :
    (r.stateAt b (.inl (G.source e))).parent = some e ∨
      (r.stateAt b (.inl (G.target e))).parent = some (G.reverse e) := by
  classical
  let occurs (j : Nat) := ∃ p, InstallsOn r (G.source e) j p ∨ InstallsOn r (G.target e) j p
  have below (j : Nat) (found : occurs j) : j < b := by
    obtain ⟨p,witness | witness⟩ := found <;>
      obtain ⟨t,l,f,mode,tail,event,head⟩ := witness <;>
      exact Nat.lt_of_not_ge (fun later => noInstall _ (j+1) (later.trans (Nat.le_succ _))
        j later (Nat.lt_succ_self _) t p l f mode tail event head)
  obtain ⟨j,after,seen⟩ := seed
  let k := Nat.findGreatest occurs b
  have mostRecent : occurs k := Nat.findGreatest_spec (below j seen).le seen
  have afterA : a ≤ k := after.trans (Nat.le_findGreatest (below j seen).le seen)
  have beforeB : k < b := below k mostRecent
  have noneLater (h : Nat) (later : k < h) (seen : occurs h) : False :=
    Nat.findGreatest_is_greatest later (below h seen).le seen
  have parentOnPort {q p : Port}
      (sameEndpoints : (G.source q = G.source e ∧ G.target q = G.target e) ∨
        (G.source q = G.target e ∧ G.target q = G.source e))
      (localBranch : HasBranch (r.stateAt k) (G.source q) q)
      (remoteBranch : HasBranch (r.stateAt k) (G.target q) (G.reverse q))
      (installed : InstallsOn r (G.source q) k p) :
      (r.stateAt b (.inl (G.source q))).parent = some q := by
    have localEndpoint : G.source q = G.source e ∨ G.source q = G.target e :=
      sameEndpoints.elim (fun eq => Or.inl eq.1) (fun eq => Or.inr eq.1)
    have remoteEndpoint : G.target q = G.source e ∨ G.target q = G.target e :=
      sameEndpoints.elim (fun eq => Or.inr eq.2) (fun eq => Or.inl eq.2)
    have stableParent := (metadata_preserved_without_installation fair.1 beforeB
      (i := G.source q) fun h start _ t edge l f mode tail event head =>
        noneLater h start (⟨edge,localEndpoint.elim
          (fun eq => Or.inl (eq ▸ ⟨t,l,f,mode,tail,event,head⟩ : InstallsOn r _ _ _))
          (fun eq => Or.inr (eq ▸ ⟨t,l,f,mode,tail,event,head⟩ : InstallsOn r _ _ _))⟩)).2.2
    by_cases eq : q = p
    · exact stableParent.trans (eq ▸ installed.parent_at_next fair.1)
    · obtain ⟨h,late,hit⟩ := fair_installation_forwards_on_other_branch fair installed eq
        localBranch live (fun h late => active h (afterA.trans late.le) _
          (by simpa only [List.mem_cons,List.not_mem_nil,or_false] using remoteEndpoint)) remoteBranch
      exact (noneLater h late ⟨G.reverse q,remoteEndpoint.elim
        (fun eq => Or.inl (eq ▸ hit)) (fun eq => Or.inr (eq ▸ hit))⟩).elim
  have left := branch_persists fair.1.2 afterA sourceBranch
  have right := branch_persists fair.1.2 afterA targetBranch
  obtain ⟨p,fromLeft | fromRight⟩ := mostRecent
  · exact Or.inl (parentOnPort (Or.inl ⟨rfl,rfl⟩) left right fromLeft)
  · have reversedRight : HasBranch (r.stateAt k) (G.source (G.reverse e)) (G.reverse e) := by
      simpa only [G.source_reverse] using right
    have reversedLeft : HasBranch (r.stateAt k) (G.target (G.reverse e)) (G.reverse (G.reverse e)) := by
      simpa only [G.target_reverse,G.reverse_reverse] using left
    have fromRight' : InstallsOn r (G.source (G.reverse e)) k p := by
      simpa only [G.source_reverse] using fromRight
    have parent := parentOnPort (Or.inr ⟨G.source_reverse e,G.target_reverse e⟩)
      reversedRight reversedLeft fromRight'
    rw [G.source_reverse e] at parent
    exact Or.inr parent

end Fair

/-- With a stable parent orientation on a mutually selected edge,
the endpoint using that edge as its parent has a saved direct Accept,
with weight equal to the shared edge's own weight. -/
theorem mutual_branch_best_with_parent_has_accept (run : r.IsExecution (network G))
    {b e} (selected : MutualBranchBest G (r.stateAt b) e)
    (parent : (r.stateAt b (.inl (G.source e))).parent = some e ∨
      (r.stateAt b (.inl (G.target e))).parent = some (G.reverse e)) :
    ∃ q, (q = e ∨ q = G.reverse e) ∧
      (r.stateAt b (.inl (G.source q))).parent = some q ∧
      ∃ j < b, Nonempty (AcceptExchange G r j (G.source q) q) ∧
        (r.stateAt b (.inl (G.source q))).bestWeight = some (G.weight q) := by
  have direct {q : Port} (best : (r.stateAt b (.inl (G.source q))).bestHop = some q)
      (parent : (r.stateAt b (.inl (G.source q))).parent = some q) :=
    (best_hop_has_probe_or_nonparent_report run best).resolve_right (fun report => by
      obtain ⟨a,prior,v,t,sent,nonparent,weight⟩ := report
      exact nonparent parent)
  rcases parent with left | right
  · exact ⟨e,Or.inl rfl,left,direct selected.1 left⟩
  · have opposite : (r.stateAt b (.inl (G.source (G.reverse e)))).parent = some (G.reverse e) :=
      (G.source_reverse e).symm ▸ right
    exact ⟨G.reverse e,Or.inr rfl,opposite,direct selected.2.2.1 opposite⟩



end DistributedAlgorithms.GHS.Protocol

