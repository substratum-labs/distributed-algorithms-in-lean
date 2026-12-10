import DistributedAlgorithms.IOA.AsyncHybridBFSIntegratedReport
import Mathlib.Data.Fintype.Card

namespace DistributedAlgorithms.HybridBFS.Integrated

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge] [Countable Node] [Countable Edge]
variable {G : Wiring Node Edge} {root : Node} {b : Block}
variable {old : Node → Option Nat} {parents : Node → Option Edge}

private theorem no_local_command {s : Config Node Edge}
    (disabled : ∀ c, ¬ (tasks G root b old parents).Enabled c s)
    {i : Node} {a : Act Node Edge} {t : LocalState Edge}
    (owner : LocallyControlled (process G root b old parents i) a)
    (move : localStep G root b old parents i (node s i) a t) : False := by
  let P := PointToPoint.localTasks (endpoints G root b old parents) (processTasks G root b old parents)
  obtain ⟨c,member⟩ := ((processTasks G root b old parents i).covers a).mp owner
  exact disabled ⟨.inl i,c⟩ ((family_task_enabled_iff
    (PointToPoint.compatible (endpoints G root b old parents)) P s (.inl i) c).mpr ⟨a,t,member,move⟩)

private theorem disabled_channels {s : Config Node Edge}
    (disabled : ∀ c, ¬ (tasks G root b old parents).Enabled c s) (e : Edge) :
    transit s e = [] := by
  by_contra waiting
  have localEnabled := (LabeledFIFO.deliveryTask_enabled_iff (Act := Act Node Edge) (PointToPoint.port e)
    (PointToPoint.Action.receive e) (fun frame => by simp [PointToPoint.port]) (transit s e)).mpr waiting
  exact disabled ⟨.inr e,()⟩ ((family_task_enabled_iff
    (PointToPoint.compatible (endpoints G root b old parents))
    (PointToPoint.localTasks (endpoints G root b old parents) (processTasks G root b old parents))
    s (.inr e) ()).mpr localEnabled)

private theorem disabled_acks {s : Config Node Edge}
    (disabled : ∀ c, ¬ (tasks G root b old parents).Enabled c s)
    (active : ∀ i, (node s i).stopped = false) (e : Edge) :
    (node s (G.source e)).acks e = 0 := by
  by_contra! positive
  have owner : LocallyControlled (process G root b old parents (G.source e)) (.send e .acknowledgment) := by
    simp [LocallyControlled,process,PointToPoint.role,PointToPoint.control]
  exact no_local_command disabled owner ⟨rfl,active _,by omega,rfl⟩

private theorem disabled_local_work {s : Config Node Edge}
    (disabled : ∀ c, ¬ (tasks G root b old parents).Enabled c s)
    (active : ∀ i, (node s i).stopped = false) (valid : CreditInvariant G root s) (e : Edge) :
    (node s (G.source e)).wakePending e = false ∧ (node s (G.source e)).search.work.pending e = [] ∧
      (node s (G.source e)).registrationPending e = [] := by
  have noWake : (node s (G.source e)).wakePending e = false := by
    cases flag : (node s (G.source e)).wakePending e
    · rfl
    · have owner : LocallyControlled (process G root b old parents (G.source e))
          (.send e (.work (.wake b.base))) := by
        simp [LocallyControlled,process,PointToPoint.role,PointToPoint.control]
      have engaged := valid.pendingOwned e (Or.inl flag)
      exact (no_local_command disabled owner ⟨rfl,active _,engaged,flag,rfl,rfl⟩).elim
  refine ⟨noWake,?_,?_⟩
  · cases pending : (node s (G.source e)).search.work.pending e with
    | nil => rfl
    | cons frame tail =>
      have owner : LocallyControlled (process G root b old parents (G.source e))
          (.send e (.work (.search frame))) := by
        simp [LocallyControlled,process,PointToPoint.role,PointToPoint.control]
      have engaged := valid.pendingOwned e (Or.inr (Or.inl (by simp [pending])))
      exact (no_local_command disabled owner ⟨rfl,active _,engaged,tail,pending,rfl⟩).elim
  · cases pending : (node s (G.source e)).registrationPending e with
    | nil => rfl
    | cons flag tail =>
      have owner : LocallyControlled (process G root b old parents (G.source e))
          (.send e (.work (.register flag))) := by
        simp [LocallyControlled,process,PointToPoint.role,PointToPoint.control]
      have engaged := valid.pendingOwned e (Or.inr (Or.inr (by simp [pending])))
      exact (no_local_command disabled owner ⟨rfl,active _,engaged,tail,pending,rfl⟩).elim

variable [Finite Node]

private theorem no_engagement_when_disabled {s : Config Node Edge}
    (disabled : ∀ c, ¬ (tasks G root b old parents).Enabled c s)
    (active : ∀ i, (node s i).stopped = false) (valid : CreditInvariant G root s)
    (rootClear : (node s root).engagedVia = none) :
    ∀ i, i ≠ root → (node s i).engagedVia = none := by
  let descend := Function.swap (Relation.TransGen (holdsCreditFor G s))
  let _ : IsTrans Node descend := ⟨fun _ _ _ first second => second.trans first⟩
  let _ : Std.Irrefl descend := ⟨fun _ => valid.acyclic.transGen.irrefl.irrefl _⟩
  have finiteDescent := Finite.wellFounded_of_trans_of_irrefl descend
  intro i
  induction i using finiteDescent.induction with
  | h i ih =>
    intro notRoot
    cases held : (node s i).engagedVia with
    | none => rfl
    | some parent =>
      have isChildless : ∀ e, G.source e = i →
          (node s (G.target e)).engagedVia ≠ some e := by
        intro e source child
        have notRoot' : G.target e ≠ root := by
          intro atRoot
          rw [atRoot,rootClear] at child
          contradiction
        have relation : descend (G.target e) i := Relation.TransGen.single ⟨e,source,child⟩
        have none := ih (G.target e) relation notRoot'
        rw [none] at child
        contradiction
      have ready : ready G i (node s i) := by
        intro e source
        have localWork := disabled_local_work disabled active valid e
        have balance := valid.balanced e
        unfold credit at balance
        have acks := disabled_acks disabled active (G.reverse e)
        rw [G.source_reverse] at acks
        rw [disabled_channels disabled e,disabled_channels disabled (G.reverse e),acks] at balance
        rw [ite_eq_right (isChildless e source)] at balance
        exact source ▸ ⟨localWork.1,localWork.2.1,localWork.2.2,by simpa using balance⟩
      have owner : LocallyControlled (process G root b old parents i) (.internal i .release) := by
        simp [LocallyControlled,process,PointToPoint.role,PointToPoint.control]
      exact (no_local_command disabled owner ⟨rfl,notRoot,active i,ready,parent,held,rfl⟩).elim

omit [Countable Node] [Countable Edge] [Finite Node] in
private theorem root_never_engages {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G root b old parents)) (n : Nat) :
    (node (r.stateAt n) root).engagedVia = none := by
  induction n with
  | zero =>
    have init : node (r.stateAt 0) root = makeInitial G old parents root := run.1 (.inl root)
    rw [init]
    rfl
  | succ n ih =>
    cases hit : r.events.get? n with
    | none => simpa [Path.stateAt,hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      have move := run.2 _ _ _ hit
      rw [Path.poststate hit]
      by_cases here : actor G a = root
      · cases held : (node t root).engagedVia with
        | none => rfl
        | some e =>
          have action := actor_step move
          rw [here] at action
          rcases local_parent_retained_or_received action held with prior | ⟨_,_,_,idle⟩
          · rw [ih] at prior
            contradiction
          · exact (idle (Or.inl rfl)).elim
      · rw [other_endpoint move here]
        exact ih

theorem report_latched_at_disabled {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G root b old parents)) (live : NoStops r) (n : Nat)
    (disabled : ∀ c, ¬ (tasks G root b old parents).Enabled c (r.stateAt n)) :
    (node (r.stateAt n) root).reported = true := by
  let s := r.stateAt n
  have active (i : Node) := actual_running run live n i
  have valid := actual_credits run live n
  have rootClear := root_never_engages run n
  have none (i : Node) : (node s i).engagedVia = none := by
    by_cases atRoot : i = root
    · subst i
      exact rootClear
    · exact no_engagement_when_disabled disabled active valid rootClear i atRoot
  have ready : ready G root (node s root) := by
    intro e source
    have pending := disabled_local_work disabled active valid e
    have zero := valid.balanced e
    unfold credit at zero
    rw [disabled_channels disabled e,none,disabled_channels disabled (G.reverse e)] at zero
    have noAck := disabled_acks disabled active (G.reverse e)
    rw [G.source_reverse] at noAck
    rw [noAck] at zero
    exact source ▸ ⟨pending.1,pending.2.1,pending.2.2,by simpa using zero⟩
  have started : (node s root).search.started = true := by
    cases begun : (node s root).search.started
    · have owner : LocallyControlled (process G root b old parents root) (.internal root .begin) := by
        simp [LocallyControlled,process,PointToPoint.role,PointToPoint.control]
      exact (no_local_command disabled owner ⟨rfl,rfl,active root,begun,rfl⟩).elim
    · rfl
  cases reported : (node s root).reported
  · have owner : LocallyControlled (process G root b old parents root) (.respond root ()) := by
      simp [LocallyControlled,process,PointToPoint.role,PointToPoint.control]
    exact (no_local_command disabled owner ⟨rfl,rfl,active root,started,ready,reported,rfl⟩).elim
  · rfl

omit [Countable Node] [Countable Edge] [Finite Node] in
private theorem reported_rise {i : Node} {s t : LocalState Edge} {a : Act Node Edge}
    (move : localStep G root b old parents i s a t) (latched : t.reported = true) :
    s.reported = true ∨ a = .respond i () := by
  cases a with
  | invoke _ x => exact x.elim
  | respond j u =>
    cases u
    exact Or.inr (move.1 ▸ rfl)
  | stop j =>
    obtain ⟨_,rfl⟩ := move
    exact Or.inl latched
  | internal j command =>
    cases command with
    | begin =>
      obtain ⟨_,_,_,_,rfl⟩ := move
      left
      unfold activate at latched
      split at latched <;> exact latched
    | release =>
      obtain ⟨_,_,_,_,_,_,rfl⟩ := move
      exact Or.inl latched
  | send e frame =>
    cases frame with
    | acknowledgment =>
      obtain ⟨_,_,_,rfl⟩ := move
      exact Or.inl latched
    | work job =>
      cases job <;> obtain ⟨_,_,_,_,_,rfl⟩ := move <;> exact Or.inl latched
  | receive e frame =>
    cases frame with
    | acknowledgment =>
      obtain ⟨_,rfl⟩ := move
      exact Or.inl latched
    | work job =>
      obtain ⟨_,rfl⟩ := move
      left
      unfold receiveWork at latched
      split at latched
      · exact latched
      · unfold engageOrAck at latched
        have prior : (perform G b old parents i e job s).reported = true := by
          split at latched <;> exact latched
        cases job with
        | search | register => exact prior
        | wake tag =>
          simp only [perform] at prior
          by_cases authorized : tag = b.base ∧ parents i = some e
          · rw [ite_eq_left authorized] at prior
            cases status : s.search.started <;> simpa [activate,status] using prior
          · rwa [ite_eq_right authorized] at prior

omit [Countable Node] [Countable Edge] [Finite Node] in
private theorem latched_has_report {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G root b old parents)) (n : Nat)
    (reported : (node (r.stateAt n) root).reported = true) :
    ∃ k < n, ∃ t, r.events.get? k = some (.respond root (),t) := by
  induction n with
  | zero =>
    have init : node (r.stateAt 0) root = makeInitial G old parents root := run.1 (.inl root)
    rw [init] at reported
    contradiction
  | succ n ih =>
    have previous (witness : (node (r.stateAt n) root).reported = true) :
        ∃ k < n+1, ∃ t, r.events.get? k = some (.respond root (),t) := by
      obtain ⟨k,earlier,t,hit⟩ := ih witness
      exact ⟨k,earlier.trans (Nat.lt_succ_self _),t,hit⟩
    cases hit : r.events.get? n with
    | none => exact previous (by simpa [Path.stateAt,hit] using reported)
    | some event =>
      obtain ⟨a,t⟩ := event
      have move := run.2 _ _ _ hit
      rw [Path.poststate hit] at reported
      by_cases here : actor G a = root
      · have action := actor_step move
        rw [here] at action
        rcases reported_rise action reported with prior | now
        · exact previous prior
        · exact ⟨n,Nat.lt_succ_self _,t,now ▸ hit⟩
      · rw [other_endpoint move here] at reported
        exact previous reported

/-- In a fair stop-free execution with a finite quiet suffix the root
has actually reported. Boundedness of the controller traffic supplies
the remaining finite-suffix hypothesis separately. -/
theorem fair_quiet_has_report {r : Path (Config Node Edge) (Act Node Edge)}
    (fair : r.IsFairExecution (tasks G root b old parents)) (live : NoStops r)
    {cut : Nat} (quiet : ∀ k ≥ cut, r.events.get? k = none) :
    ∃ n < cut, ∃ t, r.events.get? n = some (.respond root (),t) := by
  have constant (j : Nat) (after : cut ≤ j) : r.stateAt j = r.stateAt cut := by
    induction after with
    | refl => rfl
    | @step k later ih => simp [Path.stateAt,quiet k later,ih]
  have disabled (c : (tasks G root b old parents).Task) :
      ¬ (tasks G root b old parents).Enabled c (r.stateAt cut) := by
    intro ready
    rcases fair.2 c with occurs | off
    · obtain ⟨j,after,a,t,hit,_⟩ := occurs cut
      rw [quiet j after] at hit
      contradiction
    · obtain ⟨j,after,impossible⟩ := off cut
      exact impossible ((constant j after).symm ▸ ready)
  exact latched_has_report fair.1 cut (report_latched_at_disabled fair.1 live cut disabled)

end DistributedAlgorithms.HybridBFS.Integrated

