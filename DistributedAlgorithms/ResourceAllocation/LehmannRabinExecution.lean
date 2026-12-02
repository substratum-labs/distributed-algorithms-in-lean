import DistributedAlgorithms.ResourceAllocation.LehmannRabin

/-! Lynch, *Distributed Algorithms*, §11.4.
Fair executions give deterministic exit service and independent progress
for the supported-step semantics. -/
namespace DistributedAlgorithms.ResourceAllocation.LehmannRabin

open IOA SharedMemory.LocalReplay
open MutualExclusion hiding Solves
open RightLeftDP (closed_step_port_input_iff)

variable {n : Nat} {U : Collection (sig n)}
variable {P : TaskPartition (closed (machine n) U)}
variable {r : Path (Config U) (Label (sig n))}

theorem isControlledOp_iff_processOp {i : Fin n} (op : Op (ports (sig n)) i) :
    IsControlledOp op ↔ processOp op = true := by
  cases op with
  | port d b => cases d <;> simp [IsControlledOp, processOp]
  | internal _ | access _ _ | user _ => simp [IsControlledOp, processOp]

/-- Every trying or exiting process has a controlled action enabled. -/
theorem enabled_of_activePC {s : Config U} {i : Fin n}
    (active : activePC (s.1.proc i).pc) : Enabled (machine n) U s i := by
  rw [enabled_iff_local]
  cases h : (s.1.proc i).pc with
  | rem => exact (active.1 h).elim
  | crit => exact (active.2 h).elim
  | flip => exact ⟨.internal .flip, ⟨⟨.wait, .right⟩, h, .inl rfl⟩⟩
  | wait =>
    let d := (s.1.proc i).first
    exact ⟨.access (sideFork i d) (mkAccess i d .pollFirst), h, rfl⟩
  | second =>
    let d := oppSide (s.1.proc i).first
    exact ⟨.access (sideFork i d) (mkAccess i d .checkSecond), h, rfl⟩
  | drop =>
    let d := (s.1.proc i).first
    exact ⟨.access (sideFork i d) (mkAccess i d .dropFirst), h, rfl⟩
  | leaveTry => exact ⟨.port .output .grant, ⟨{ s.1.proc i with pc := .crit }, h, rfl⟩⟩
  | resetRight => exact ⟨.access (sideFork i .right) (mkAccess i .right .reset), h⟩
  | resetLeft => exact ⟨.access (sideFork i .left) (mkAccess i .left .reset), h⟩
  | leaveExit => exact ⟨.port .output .done, ⟨{ s.1.proc i with pc := .rem }, h, rfl⟩⟩

theorem active_enabled {s : Config U} (reach : Reachable (machine n) U s)
    {i : Fin n} (active : Active (regionAt U s i)) : Enabled (machine n) U s i := by
  rw [regionAgree_of_reachable reach i, active_expectedRegion_iff] at active
  exact enabled_of_activePC active

private theorem same_local_before_owned
    (run : r.IsExecution (closed (machine n) U)) {i : Fin n} {k l : Nat}
    (active : activePC ((r.stateAt k).1.proc i).pc)
    (after : k ≤ l) (before : ∀ m, k ≤ m → m < l → ¬ r.EventAt (Owned i) m) :
    (r.stateAt l).1.proc i = (r.stateAt k).1.proc i := by
  induction after with
  | refl => rfl
  | @step m hkm ih =>
    have same := ih (fun j hkj hjm => before j hkj (by omega))
    cases he : r.events.get? m with
    | none => simpa [Path.stateAt, he] using same
    | some ev =>
      obtain ⟨a,t⟩ := ev
      have preserves := proc_eq_of_non_controlled_step
        (show activePC ((r.stateAt m).1.proc i).pc by rwa [same])
        (run.2 _ _ _ he) (fun ⟨hi,hc⟩ =>
          before m hkm (by omega) ⟨a,t,he,hi,(isControlledOp_iff_processOp _).mp hc⟩)
      rw [Path.poststate he, preserves, same]

theorem next_owned_step
    (classes : ProcessTasks P) (fair : r.IsFairExecution P) {k : Nat} {i : Fin n}
    (active : activePC ((r.stateAt k).1.proc i).pc) :
    ∃ l ≥ k, ∃ op t, r.events.get? l = some (⟨i,op⟩,t) ∧
      IsControlledOp op ∧ (r.stateAt l).1.proc i = (r.stateAt k).1.proc i := by
  classical
  have ha : Active (At r k i) := by
    rw [At, regionAgree_of_reachable (reachable_at fair.1 k), active_expectedRegion_iff]
    exact active
  have existsStep := eventually_active_step_of_enabled
    (fun s j act => active_enabled (reachable_at fair.1 s) act) classes fair ha
  obtain ⟨hk, a,t,he,hi,hc⟩ := Nat.find_spec existsStep
  obtain ⟨j,op⟩ := a
  change j = i at hi
  subst j
  exact ⟨Nat.find existsStep,hk,op,t,he,(isControlledOp_iff_processOp op).mpr hc,
    same_local_before_owned fair.1 active hk
      (fun m hm hlt hit => Nat.find_min existsStep hlt ⟨hm,hit⟩)⟩

/-- Every exit receives a completion reply under weak process fairness. -/
theorem exit_service (classes : ProcessTasks P) (fair : r.IsFairExecution P) :
    IndividualService r .done := by
  have aux (i : Fin n) (fuel : Nat) : ∀ k,
      isExiting ((r.stateAt k).1.proc i) →
      exitStepsRemaining ((r.stateAt k).1.proc i).pc ≤ fuel →
      ∃ j ≥ k, ReplyAt r j i .done := by
    induction fuel with
    | zero =>
      intro k hx bound
      exact (Nat.not_lt_of_ge bound (exitStepsRemaining_pos hx)).elim
    | succ fuel ih =>
      intro k hx bound
      obtain ⟨l, hkl, op,t,he,hctrl,hsame⟩ :=
        next_owned_step classes fair (activePC_of_isExiting hx)
      have hxl : isExiting ((r.stateAt l).1.proc i) := by rwa [hsame]
      rcases exit_controlled_step hxl hctrl (fair.1.2 _ _ _ he) with
        rfl | ⟨hn, decrease⟩
      · exact ⟨l,hkl,t,he⟩
      · rw [hsame] at decrease
        rw [← Path.poststate he] at hn decrease
        obtain ⟨j,hlj,hdone⟩ := ih (l+1) hn (by omega)
        exact ⟨j,by omega,hdone⟩
  intro k i hx
  have hpc : isExiting ((r.stateAt k).1.proc i) := by
    rw [At, regionAgree_of_reachable (reachable_at fair.1 k)] at hx
    exact (expectedRegion_eq_exit_iff _).mp hx
  exact aux i _ k hpc le_rfl

theorem exitProgress (classes : ProcessTasks P) : ExitProgress P := by
  intro r fair k h
  obtain ⟨i,hx⟩ := h
  obtain ⟨j,hkj,t,ht⟩ := exit_service classes fair k i hx
  exact ⟨j,hkj,i,t,ht⟩

/-- With no overlapping entry request, all initially idle competitors stay idle. -/
private theorem idle_neighbors_stay (run : r.IsExecution (closed (machine n) U))
    {k : Nat} {i : Fin n}
    (idle : ∀ j, Overlap (dpNeeds n) i j → ((r.stateAt k).1.proc j).pc = .rem)
    (noTry : ∀ l ≥ k, ∀ j, Overlap (dpNeeds n) i j → ¬ RequestAt r l j .tryEntry) :
    ∀ l ≥ k, ∀ j, Overlap (dpNeeds n) i j → ((r.stateAt l).1.proc j).pc = .rem := by
  intro l hkl
  induction hkl with
  | refl => exact idle
  | @step m hm ih =>
    intro j hj
    cases he : r.events.get? m with
    | none => simpa [Path.stateAt, he] using ih j hj
    | some ev =>
      obtain ⟨a,t⟩ := ev
      rw [Path.poststate he]
      exact rem_preserved_unless_tryEntry (ih j hj) (run.2 _ _ _ he)
        (fun h => noTry m hm j hj ⟨t,h ▸ he⟩)

theorem independentEntryProgress (hn : 3 ≤ n) (classes : ProcessTasks P) :
    IndependentEntryProgress (dpNeeds n) P := by
  intro r fair k i trying idle
  by_cases competes : ∃ l ≥ k, ∃ j, Overlap (dpNeeds n) i j ∧ RequestAt r l j .tryEntry
  · obtain ⟨l,hkl,j,hj,hr⟩ := competes
    exact ⟨l,hkl,.inr ⟨j,hj,hr⟩⟩
  have noTry l (hl : k ≤ l) j hj (req : RequestAt r l j .tryEntry) :=
    competes ⟨l,hl,j,hj,req⟩
  have idlePC j (hj : Overlap (dpNeeds n) i j) : ((r.stateAt k).1.proc j).pc = .rem := by
    have h := idle j hj
    rw [At, regionAgree_of_reachable (reachable_at fair.1 k)] at h
    exact (expectedRegion_eq_remainder_iff _).mp h
  have allIdle := idle_neighbors_stay fair.1 idlePC noTry
  have aux (fuel : Nat) : ∀ m ≥ k, isTrying ((r.stateAt m).1.proc i) →
      isolatedEntrySteps ((r.stateAt m).1.proc i).pc ≤ fuel → ∃ l ≥ m, ReplyAt r l i .grant := by
    induction fuel with
    | zero =>
      intro m hm htry bound
      exact (Nat.not_lt_of_ge bound (isolatedEntrySteps_pos htry)).elim
    | succ fuel ih =>
      intro m hm htry bound
      obtain ⟨l,hml,op,t,he,hctrl,hsame⟩ :=
        next_owned_step classes fair (activePC_of_isTrying htry)
      have htl : isTrying ((r.stateAt l).1.proc i) := by rwa [hsame]
      have inv := machineInvariant_of_reachable hn (reachable_at fair.1 l)
      rcases isolated_entry_controlled_step hn inv htl (allIdle l (hm.trans hml)) hctrl
        (fair.1.2 _ _ _ he) with rfl | ⟨hnxt,dec⟩
      · exact ⟨l,hml,t,he⟩
      · rw [hsame] at dec
        rw [← Path.poststate he] at hnxt dec
        obtain ⟨j,hlj,hg⟩ := ih (l+1) (by omega) hnxt (by omega)
        exact ⟨j,by omega,hg⟩
  have htry : isTrying ((r.stateAt k).1.proc i) := by
    rw [At, regionAgree_of_reachable (reachable_at fair.1 k)] at trying
    exact (expectedRegion_eq_trying_iff _).mp trying
  obtain ⟨l,hkl,hgrant⟩ := aux _ k le_rfl htry le_rfl
  exact ⟨l,hkl,.inl hgrant⟩

theorem independentProgress (hn : 3 ≤ n) (classes : ProcessTasks P) :
    IndependentProgress (dpNeeds n) P :=
  ⟨independentEntryProgress hn classes, fun r fair k i hx _ => by
    obtain ⟨l,hkl,hdone⟩ := exit_service classes fair k i hx
    exact ⟨l,hkl,.inl hdone⟩⟩

theorem hasIndependentProgress (hn : 3 ≤ n) :
    HasIndependentProgress (dpNeeds n) (machine n) :=
  fun _ _ classes => independentProgress hn classes

section MatchedDraws

/-- During the initial request round, the first k users have entered trying. -/
private def requestPrefix (n k : Nat) : Config (dpUsers (sig n)) :=
  (⟨fun i => ⟨if i.val < k then .flip else .rem, .right⟩, fun _ => false⟩,
   fun i => if i.val < k then .trying else .remainder)

private theorem requestPrefix_step {n k : Nat} (hk : k < n) :
    (closed (machine n) (dpUsers (sig n))).step (requestPrefix n k)
      ⟨⟨k,hk⟩,.port .input .tryEntry⟩ (requestPrefix n (k+1)) := by
  apply closed_step_port_input_iff.mpr
  refine ⟨?_,rfl,?_,?_,?_⟩
  · simp [requestPrefix, portStep]
  · intro j hj
    have hjval : j.val ≠ k := fun he => hj (Fin.ext he)
    have eq : (j.val ≤ k) = (j.val < k) := propext (by omega)
    simp [requestPrefix, eq]
    rfl
  · simp [requestPrefix, dpUsers, Request.source, Request.target]
  · intro j hj
    have hjval : j.val ≠ k := fun he => hj (Fin.ext he)
    have eq : (j.val ≤ k) = (j.val < k) := propext (by omega)
    simp [requestPrefix, eq]

private theorem requestPrefix_full {n : Nat} (hn : 1 ≤ n) :
    infCycleConfig (requestPrefix n n) 0 = requestPrefix n n := by
  apply config_ext
  · funext i
    simp [infCycleConfig, cycleConfig, cycleProc, requestPrefix, show 0 < n by omega]
    rfl
  · funext f
    simp [infCycleConfig, cycleConfig, cycleHeap, requestPrefix, show 0 < n by omega]
    rfl
  · rfl

private def matchedState (n k : Nat) : Config (dpUsers (sig n)) :=
  if k < n then requestPrefix n k else infCycleConfig (requestPrefix n n) (k-n)

private def matchedLabel {n : Nat} (hn : 1 ≤ n) (k : Nat) : Label (sig n) :=
  if hk : k < n then ⟨⟨k,hk⟩,.port .input .tryEntry⟩ else infCycleLabel hn (k-n)

private theorem matchedStep {n : Nat} (hn : 1 ≤ n) (k : Nat) :
    (closed (machine n) (dpUsers (sig n))).step
      (matchedState n k) (matchedLabel hn k) (matchedState n (k+1)) := by
  by_cases hk : k < n
  · by_cases hnext : k+1 < n
    · simpa [matchedState, matchedLabel, hk, hnext] using requestPrefix_step hk
    · have last : k+1 = n := by omega
      simpa [matchedState, matchedLabel, hk, hnext, last, requestPrefix_full hn] using
        requestPrefix_step hk
  · have hnext : ¬ k+1 < n := by omega
    have next : k+1-n = (k-n)+1 := by omega
    simpa [matchedState, matchedLabel, hk, hnext, next] using
      infCycle_step hn (requestPrefix n n) (k-n)

private def matchedEvents {n : Nat} (hn : 1 ≤ n) (k : Nat) :
    Label (sig n) × Config (dpUsers (sig n)) :=
  (matchedLabel hn k, matchedState n (k+1))

/-- Example 11.4.1 starts with a round of entry requests and repeats fair
rounds in which every process chooses its right fork first. -/
def matchedPath {n : Nat} (hn : 1 ≤ n) :
    Path (Config (dpUsers (sig n))) (Label (sig n)) :=
  ⟨matchedState n 0, Word.ofStream (matchedEvents hn)⟩

theorem matchedPath_stateAt {n : Nat} (hn : 1 ≤ n) (k : Nat) :
    (matchedPath hn).stateAt k = matchedState n k := by
  cases k <;> rfl

private theorem matched_never_critical {n : Nat} (k : Nat) (i : Fin n) :
    regionAt (dpUsers (sig n)) (matchedState n k) i ≠ .critical := by
  by_cases hk : k < n
  · simp only [matchedState, ite_eq_left hk, requestPrefix, regionAt, dpUsers]
    split <;> decide
  · simp [matchedState, hk, requestPrefix, infCycleConfig, cycleConfig, regionAt, dpUsers]

theorem matchedPath_fair {n : Nat} (hn : 1 ≤ n) :
    (matchedPath hn).IsFairExecution (tasks (machine n) (dpUsers (sig n))) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · have hn0 : 0 < n := by omega
    simp only [matchedPath, matchedState, ite_eq_left hn0]
    refine RightLeftDP.closed_initial_iff.mpr ⟨⟨?_,?_⟩,?_⟩
    · intro i; simp [requestPrefix]
    · intro _; rfl
    · intro i; simp [dpUsers, requestPrefix]
  · intro k a t he
    change some (matchedEvents hn k) = some (a,t) at he
    have event := Option.some.inj he
    have ha : a = matchedLabel hn k := (congrArg Prod.fst event).symm
    have ht : t = matchedState n (k+1) := (congrArg Prod.snd event).symm
    rw [ha,ht,matchedPath_stateAt]
    exact matchedStep hn k
  · rw [Path.fair_iff_of_infinite _ _ (v := matchedEvents hn) rfl]
    rintro ⟨i,b⟩
    cases b with
    | false =>
      right
      intro k
      let l := max k n
      have hnl : n ≤ l := Nat.le_max_right _ _
      refine ⟨l,Nat.le_max_left _ _,?_⟩
      apply userTask_not_enabled_of_trying
      simp [matchedPath_stateAt, matchedState, not_lt.mpr hnl, infCycleConfig, cycleConfig,
        requestPrefix]
      rfl
    | true =>
      left
      intro k
      obtain ⟨l,hkl,ha⟩ := infCycle_visits_all hn k i
      refine ⟨n+l,by omega,?_⟩
      have hnl : ¬ n+l < n := by omega
      simp [matchedEvents, matchedLabel, hnl, ha, tasks, processOp]

theorem matchedPath_supported {n : Nat} (hn : 1 ≤ n) :
    (matchedPath hn).IsExecution ((closedProb n (dpUsers (sig n))).ordinary) := by
  have legal := (matchedPath_fair hn).1
  exact ⟨(closedProb_ordinary_initial_iff _ _).mpr legal.1,
    fun _ a t he => (closedProb_ordinary_step_iff _ _ a t).mpr (legal.2 _ _ _ he)⟩

/-- The matched-draw execution is fair and all users try at time n.
No user reaches the critical region at any boundary. -/
theorem example_11_4_1 {n : Nat} (hn : 3 ≤ n) :
    ∃ r : Path (Config (dpUsers (sig n))) (Label (sig n)),
      r.IsFairExecution (tasks (machine n) (dpUsers (sig n))) ∧
      (∀ i, At r n i = .trying) ∧
      (∀ k i, At r k i ≠ .critical) := by
  have hn1 : 1 ≤ n := by omega
  refine ⟨matchedPath hn1, matchedPath_fair hn1,?_,?_⟩
  · intro i
    rw [At, matchedPath_stateAt]
    simp [matchedState, infCycleConfig, cycleConfig, requestPrefix, regionAt, dpUsers]
  · intro k i
    rw [At, matchedPath_stateAt]
    exact matched_never_critical k i

end MatchedDraws

end DistributedAlgorithms.ResourceAllocation.LehmannRabin
