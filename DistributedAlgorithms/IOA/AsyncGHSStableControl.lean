import DistributedAlgorithms.IOA.AsyncGHSForestInitiateFiniteness
import DistributedAlgorithms.IOA.AsyncGHSConnectStall

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

private theorem monotone_flags_settle {α : Type} [Finite α] (present : α → Nat → Prop)
    (monotone : ∀ a {m n}, m ≤ n → present a m → present a n) :
    ∃ b, ∀ a n, b ≤ n → (present a n ↔ present a b) := by
  classical
  let chosen (a : α) := if has : ∃ n, present a n then has.choose else 0
  obtain ⟨b,upper⟩ := (Set.finite_range chosen).bddAbove
  refine ⟨b,?_⟩
  intro a n later
  refine ⟨fun yes => ?_,monotone a later⟩
  have someIndex : ∃ j, present a j := ⟨n,yes⟩
  have observed : present a (chosen a) := by
    simpa only [chosen,dite_eq_left someIndex] using someIndex.choose_spec
  exact monotone a (upper ⟨a,rfl⟩) observed

private theorem connect_send_cutoff [Finite Port] (run : r.IsExecution (network G)) :
    ∃ b, ∀ n p l t, r.events.get? n = some (.send p (.connect l),t) → n < b := by
  classical
  let observed (p : Port) := if has : ∃ n l t, r.events.get? n = some (.send p (.connect l),t)
    then has.choose else 0
  obtain ⟨last,upper⟩ := (Set.finite_range observed).bddAbove
  refine ⟨last+1,?_⟩
  intro n p l t actual
  have seen : ∃ j k u, r.events.get? j = some (.send p (.connect k),u) := ⟨n,l,t,actual⟩
  obtain ⟨tag,post,event⟩ := seen.choose_spec
  have same := connect_send_index_unique run actual event
  have earlier : seen.choose ≤ last := by simpa only [observed,dite_eq_left seen] using upper ⟨p,rfl⟩
  exact Nat.lt_succ_of_le (same.symm ▸ earlier)

private theorem branch_statuses_settle [Finite Node] [Finite Port]
    (run : r.IsExecution (network G)) :
    ∃ b, ∀ n, b ≤ n → ∀ i p, (r.stateAt n (.inl i)).status p = (r.stateAt b (.inl i)).status p := by
  obtain ⟨b,stableBranch⟩ := monotone_flags_settle
    (fun (a : Node × Port) n => HasBranch (r.stateAt n) a.1 a.2)
    (fun _ _ _ earlier old => branch_persists run.2 earlier old)
  obtain ⟨c,stableNonbasic⟩ := monotone_flags_settle
    (fun (a : Node × Port) n => (r.stateAt n (.inl a.1)).status a.2 ≠ .basic)
    (fun _ _ _ earlier old => nonbasic_persists run.2 earlier old)
  let boundary := max b c
  refine ⟨boundary,?_⟩
  intro n later i p
  have branch := (stableBranch (i,p) n ((le_max_left b c).trans later)).trans
    (stableBranch (i,p) boundary (le_max_left b c)).symm
  have nonbasic := (stableNonbasic (i,p) n ((le_max_right b c).trans later)).trans
    (stableNonbasic (i,p) boundary (le_max_right b c)).symm
  change ((r.stateAt n (.inl i)).status p = .branch ↔
    (r.stateAt boundary (.inl i)).status p = .branch) at branch
  change ((r.stateAt n (.inl i)).status p ≠ .basic ↔
    (r.stateAt boundary (.inl i)).status p ≠ .basic) at nonbasic
  cases hn : (r.stateAt n (.inl i)).status p <;>
    cases hm : (r.stateAt boundary (.inl i)).status p <;>
    simp_all

section Fair

variable [Countable Node] [Countable Port] [Finite Node] [Finite Port]

/-- Under the Branch forest invariant, the stable suffix has no
remaining physical Connect or Initiate sends, no Initiate
installations, and no port-status or fragment metadata changes. -/
theorem stable_control_suffix_of_branch_forest
    (W : WeightedLinks Node Port) (fair : r.IsFairExecution (tasks W.toLinks))
    (live : ∀ n i, (r.stateAt n (.inl i)).stopped = false)
    (onePort : ∀ {q p}, W.source q = W.source p → W.target q = W.target p → q = p)
    (forest : ∀ n, (BranchGraph W (r.stateAt n)).IsAcyclic) :
    ∃ b,
      (∀ n ≥ b, ∀ p l t, r.events.get? n ≠ some (.send p (.connect l),t)) ∧
      (∀ n ≥ b, ¬ IsInitiateSend r n) ∧
      (∀ i n, b ≤ n → NoInstallation r i b n) ∧
      (∀ n, b ≤ n → ∀ i,
        (r.stateAt n (.inl i)).core = (r.stateAt b (.inl i)).core ∧
        (r.stateAt n (.inl i)).level = (r.stateAt b (.inl i)).level ∧
        (r.stateAt n (.inl i)).parent = (r.stateAt b (.inl i)).parent ∧
        ∀ p, (r.stateAt n (.inl i)).status p = (r.stateAt b (.inl i)).status p) := by
  obtain ⟨conn,connectBefore⟩ := connect_send_cutoff fair.1
  obtain ⟨init,initiateBefore⟩ := initiate_send_indices_bounded_of_branch_forest W fair live onePort forest
  obtain ⟨install,installsBefore⟩ := bounded_initiate_sends_bound_installation_indices fair.1 initiateBefore
  obtain ⟨status,statusAfter⟩ := branch_statuses_settle fair.1
  let b := max (max conn init) (max install status)
  have connectBound : conn ≤ b := (le_max_left conn init).trans (le_max_left ..)
  have initiateBound : init ≤ b := (le_max_right conn init).trans (le_max_left ..)
  have installBound : install ≤ b := (le_max_left install status).trans (le_max_right ..)
  have statusBound : status ≤ b := (le_max_right install status).trans (le_max_right ..)
  have noInstall (i : Node) (n : Nat) (later : b ≤ n) : NoInstallation r i b n := by
    intro k lower upper
    exact installsBefore i n (installBound.trans later) k (installBound.trans lower) upper
  refine ⟨b,fun n later p l t event => (connectBefore n p l t event).not_ge (connectBound.trans later),
    fun n later event => (initiateBefore n event).not_ge (initiateBound.trans later),noInstall,?_⟩
  intro n later i
  obtain ⟨core,level,parent⟩ := metadata_preserved_without_installation fair.1 later (noInstall i n later)
  exact ⟨core,level,parent,fun p =>
    (statusAfter n (statusBound.trans later) i p).trans (statusAfter b statusBound i p).symm⟩


end Fair

end DistributedAlgorithms.GHS.Protocol

