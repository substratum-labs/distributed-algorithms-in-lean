import DistributedAlgorithms.IOA.AsyncGHSOutgoingBestWitness

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- A physical route hop may fail to carry the historical numerical
bound because it was saved by a direct probe rather than a child
Report, or because its target installed a new Initiate after its
historical Report and before observation. -/
def ChangeRootWeightObstruction
    (G : Links Node Port) (r : Path (Config Node Port) (Action Node Port))
    (lastSend observation : Nat) : Prop :=
  ∃ s ≤ lastSend, ∃ e t j, j < s ∧
    r.events.get? s = some (.send e .changeRoot,t) ∧
    (r.stateAt j (.inl (G.source e))).bestHop = some e ∧
    (r.stateAt j (.inl (G.source e))).status e = .branch ∧
    ((∃ a < j, Nonempty (AcceptExchange G r a (G.source e) e) ∧
        (r.stateAt j (.inl (G.source e))).bestWeight = some (G.weight e)) ∨
     (∃ b < j, ∃ v u, r.events.get? b = some (.send (G.reverse e) (.report (some v)),u) ∧
        (r.stateAt j (.inl (G.source e))).bestWeight = some v ∧
        ∃ k, b ≤ k ∧ k < observation ∧ ∃ w p l f mode tail,
          r.events.get? k = some (.internal (G.target e) (),w) ∧
          (r.stateAt k (.inl (G.target e))).inbox = (p,.initiate l f mode) :: tail))

omit [DecidableEq Node] in

theorem ChangeRootWeightObstruction.extend {a b u v}
    (witness : ChangeRootWeightObstruction G r a u) (sends : a ≤ b) (observations : u ≤ v) :
    ChangeRootWeightObstruction G r b v := by
  obtain ⟨s,before,e,t,j,staged,sent,best,branch,accepted | ⟨k,prior,c,w,report,weight,h,after,finish,z,p,l,f,mode,tail,event,head⟩⟩ :=
    witness
  · exact ⟨s,before.trans sends,e,t,j,staged,sent,best,branch,Or.inl accepted⟩
  · exact ⟨s,before.trans sends,e,t,j,staged,sent,best,branch,Or.inr
      ⟨k,prior,c,w,report,weight,h,after,finish.trans_le observations,z,p,l,f,mode,tail,event,head⟩⟩

theorem changeRoot_hop_bound_or_obstruction
    (run : r.IsExecution (network G)) {n e t j q}
    (sent : r.events.get? n = some (.send e .changeRoot,t))
    (before : j < n) (observation : n ≤ q)
    (best : (r.stateAt j (.inl (G.source e))).bestHop = some e)
    (branch : (r.stateAt j (.inl (G.source e))).status e = .branch) :
    candidateWeight (r.stateAt q (.inl (G.target e))).bestWeight ≤
      candidateWeight (r.stateAt j (.inl (G.source e))).bestWeight ∨
    ChangeRootWeightObstruction G r n q := by
  rcases best_hop_has_exact_probe_or_peer_snapshot run best with accepted |
    ⟨b,prior,v,u,report,oldWeight,stored⟩
  · exact Or.inr ⟨n,le_rfl,e,t,j,before,sent,best,branch,Or.inl accepted⟩
  · by_cases stable : NoInstallation r (G.target e) b q
    · left
      rw [stored]
      have bound := local_minimum_persists_without_installation run.2
        ((prior.trans before).le.trans observation) stable
      rwa [oldWeight] at bound
    · refine Or.inr ⟨n,le_rfl,e,t,j,before,sent,best,branch,Or.inr ⟨b,prior,v,u,report,stored,?_⟩⟩
      by_contra! noInstall
      exact stable (fun k start finish w p l f mode tail service head =>
        noInstall k start finish w p l f mode tail service head)

/-- Along a causal ChangeRoot route the observed candidate at the
last receiver is bounded by the winning comparison's stored value,
unless an actual hop supplies a direct-probe or reinstallation
witness that prevents that numerical argument. -/
theorem ChangeRootChain.candidate_bound_or_obstruction
    (run : r.IsExecution (network G)) {e n} (chain : ChangeRootChain G r e n)
    {q} (observed : n ≤ q) :
    ∃ root k, k < n ∧ WinningParentReportAt r root k ∧
      (candidateWeight (r.stateAt q (.inl (G.target e))).bestWeight ≤
          candidateWeight (r.stateAt k (.inl root)).bestWeight ∨
        ChangeRootWeightObstruction G r n q) := by
  induction chain generalizing q with
  | @root e n t j sent earlier winner best branch =>
    exact ⟨G.source e,j,earlier,winner,
      changeRoot_hop_bound_or_obstruction run sent earlier observed best branch⟩
  | @relay e n t j u p tail a d v w sent earlier serviced head best branch
      beforeDelivery beforeService reverseSend delivery ordinal ancestry ih =>
    have received := beforeDelivery.trans beforeService
    have owner := (inbox_packet_has_receive run j (head ▸ List.mem_cons_self ..)).1
    have arrival : G.target (G.reverse p) = G.source e := (G.target_reverse p).trans owner
    obtain ⟨root,k,prior,winner,upstream | barrier⟩ := ih received.le
    · rw [arrival] at upstream
      rcases changeRoot_hop_bound_or_obstruction run sent earlier observed best branch with
        downstream | obstacle
      · exact ⟨root,k,prior.trans (received.trans earlier),winner,Or.inl (downstream.trans upstream)⟩
      · exact ⟨root,k,prior.trans (received.trans earlier),winner,Or.inr obstacle⟩
    · exact ⟨root,k,prior.trans (received.trans earlier),winner,
        Or.inr (barrier.extend (received.trans earlier).le (earlier.le.trans observed))⟩


end DistributedAlgorithms.GHS.Protocol

