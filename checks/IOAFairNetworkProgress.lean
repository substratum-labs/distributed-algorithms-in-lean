import DistributedAlgorithms.IOA.FairNetworkProgress

namespace DistributedAlgorithms.IOA.FairNetworkProgress.Checks

open ProcessChannelSafety
open DecisionNetwork (Channel)

private abbrev result (_ : Bool → Nat) := ()
private abbrev edge : Channel Bool := ⟨(false,true), by decide⟩
private abbrev emptyState := DecisionNetwork.empty Bool Nat
private abbrev ready := emptyState.write (false,false) 7
private abbrev once := ready.enqueue edge 7
private abbrev twice := once.enqueue edge 7
private abbrev delivered := twice.receive edge 7 [7]
private abbrev coords := coordinates (E := Empty) (I := Bool) (V := Nat)

private def pending : Path (State Bool Nat Empty) (Label Bool Nat Empty Unit) :=
  Path.ofList (coords emptyState)
    [(.init false 7, coords ready), (.send edge (.inl 7), coords once),
     (.send edge (.inl 7), coords twice), (.receive edge (.inl 7), coords delivered)]

private theorem pending_execution : pending.IsExecution (network result) := by
  refine ⟨empty_initial result, ?_⟩
  intro n a t hit
  rcases n with _ | _ | _ | _ | n <;> cases hit
  · exact merged_step (DecisionNetwork.Step.init false 7)
  · exact merged_step (DecisionNetwork.Step.send edge 7 (by decide))
  · exact merged_step (DecisionNetwork.Step.send edge 7 (by decide))
  · exact merged_step (DecisionNetwork.Step.deliver edge 7 [7] (by decide))

/-- One receive of 7 in this legal prefix serves only the first of the two sends of 7.
Stopping here would violate the receive obligation at ordinal one. -/
theorem duplicate_pending : pending.IsExecution (network result) ∧
    history pending (sent edge) 4 = [.inl 7,.inl 7] ∧
    history pending (received edge) 4 = [.inl 7] ∧ ¬ pending.Fair (tasks result) := by
  refine ⟨pending_execution, by decide, by decide, ?_⟩
  intro fair
  obtain ⟨j,after,⟨t,hit⟩,rank⟩ := fifo_delivery ⟨pending_execution,fair⟩
    (show At pending 2 (.send edge (.inl 7)) from ⟨_,rfl⟩)
  rcases j with _ | _ | _ | _ | j <;> first | omega | exact (by decide : (0 : Nat) ≠ 1) rank | cases hit

-- With arbitrary distance between equal sends the matched receives are distinct and ordered.
example {r : Path (State Bool Nat Empty) (Label Bool Nat Empty Unit)} (run : r.IsFairExecution (tasks result))
    {n k} (before : n < k) (s₁ : At r n (.send edge (.inl 7))) (s₂ : At r k (.send edge (.inl 7))) :
    ∃ j > n, ∃ l > k, j < l ∧ At r j (.receive edge (.inl 7)) ∧ At r l (.receive edge (.inl 7)) :=
  ordered_delivery run before s₁ s₂

-- Reinitialization may change the offered label while its link task stays the same.
example : (tasks (E := Empty) result).member (sendTask result edge) (.send edge (.inl 1)) ∧
    (tasks (E := Empty) result).member (sendTask result edge) (.send edge (.inl 2)) ∧
    ¬ (tasks (E := Empty) result).member (receiveTask result edge (.inl 1)) (.send edge (.inl 1)) :=
  ⟨⟨rfl,rfl⟩, ⟨rfl,rfl⟩, fun h => by cases h.2⟩

-- No link exists here, yet after the input the process could still decide again.
private abbrev oneResult (_ : Unit → Nat) := ()
private def singletonRun : Path (State Unit Nat Empty) (Label Unit Nat Empty Unit) :=
  Path.ofList (coordinates (DecisionNetwork.empty Unit Nat))
    [(.init () 3, coordinates ((DecisionNetwork.empty Unit Nat).write ((),()) 3))]

theorem singleton_stop : singletonRun.IsExecution (network oneResult) ∧
    ¬ singletonRun.Fair (tasks oneResult) := by
  have run : singletonRun.IsExecution (network oneResult) := by
    refine ⟨empty_initial _, ?_⟩
    intro n a t hit
    cases n <;> cases hit
    exact merged_step (DecisionNetwork.Step.init () 3)
  refine ⟨run, fun fair => no_finite_all_initialized ⟨run,fair⟩ ?_ _ rfl⟩
  rintro ⟨⟩
  exact ⟨0,3,_,rfl⟩

-- Fairness imposes no initialization requirement. The environment can withhold both inputs.
private def idle (E : Type) : Path (State Bool Nat E) (Label Bool Nat E Unit) :=
  Path.ofList (coordinates emptyState) []

theorem idle_fair (E : Type) : (idle E).IsFairExecution (tasks result) := by
  refine ⟨⟨empty_initial _, fun _ _ _ hit => by cases hit⟩, ?_⟩
  apply ((idle E).fair_iff_of_finite _ (xs := []) rfl).2
  rintro ⟨c,g⟩ on
  obtain ⟨a,t,member,step⟩ := (family_task_enabled_iff _ _ _ c g).1 on
  have owner := member.1
  cases c with
  | inl i =>
    change ProcessStep result i (fun _ => none) a t at step
    cases step with
    | init | receive => cases owner
    | send _ _ _ own => cases own
    | decide x full => cases full i
  | inr e =>
    obtain ⟨p,hit,st⟩ := step
    cases a with
    | init | decide => simp [port] at hit
    | send d m => cases m <;> cases owner
    | receive d m =>
      obtain rfl : d = e := by simpa [producer] using owner
      obtain rfl : p = (.receive,m) := by simpa [port] using hit.symm
      have impossible : [] = m :: t := st.2
      cases impossible

-- Both kinds of reception belong to one class. An extra send has no local task.
example (v : Nat) (x : Unit) :
    let P := tasks (E := Unit) result
    let receive := receiveTask result edge (.inr x)
    P.member receive (.receive edge (.inl v)) ∧ P.member receive (.receive edge (.inr x)) ∧
      ∀ c, ¬ P.member c (.send edge (.inr x)) :=
  ⟨⟨rfl,rfl⟩, ⟨rfl,rfl⟩, fun ⟨_,_⟩ h => by cases h.1⟩

-- Even with no process values, a sent extra letter has a matching FIFO ordinal.
example {r : Path (State Bool Empty Unit) (Label Bool Empty Unit Unit)}
    (run : r.IsFairExecution (tasks (fun _ => ()))) {n} (send : At r n (.send edge (.inr ()))) :
    ∃ j > n, At r j (.receive edge (.inr ())) ∧
      (history r (received edge) j).length = (history r (sent edge) n).length :=
  fifo_delivery run send

private def extraQueue (q : List (Nat ⊕ Unit)) : State Bool Nat Unit
  | .inl _ => fun _ => none
  | .inr e => if e = edge then q else []

private def extraRun : Path (State Bool Nat Unit) (Label Bool Nat Unit Unit) :=
  Path.ofList (coordinates emptyState)
    [(.send edge (.inr ()), extraQueue [.inr ()]), (.receive edge (.inr ()), coordinates emptyState)]

/-- A fair finite run can have a nonempty FIFO while its source never initializes.
The extra reception drains the queue and leaves every process slot empty. -/
theorem extra_without_init : extraRun.IsFairExecution (tasks result) ∧
    ¬ Initialized extraRun false ∧ queue (extraRun.stateAt 1) edge = [.inr ()] ∧
    (∀ i j, extraRun.stateAt 2 (.inl i) j = none) := by
  refine ⟨⟨⟨empty_initial _, ?_⟩, ?_⟩, ?_, rfl, fun _ _ => rfl⟩
  · intro n a t hit
    rcases n with _ | _ | n <;> cases hit
    all_goals
      refine ⟨?_, fun c => ?_⟩
      · change (network result).role _ ≠ .absent
        rw [network_role]
        decide
      cases c with
      | inl i => rfl
      | inr d =>
        by_cases eq : d = edge
        · subst d
          first
          | exact ⟨(.send, .inr ()), by simp [port], rfl⟩
          | exact ⟨(.receive, .inr ()), by simp [port], rfl, rfl⟩
        · simp [Participates, family_role, interface, producer, listener, eq, Ne.symm eq,
                extraRun, Path.ofList, Path.stateAt, Word.ofList, extraQueue, coordinates,
                DecisionNetwork.empty]
          rfl
  · apply (extraRun.fair_iff_of_finite _ rfl).2
    exact ((idle Unit).fair_iff_of_finite _ (xs := []) rfl).1 (idle_fair Unit).2
  · rintro ⟨n,v,t,hit⟩
    rcases n with _ | _ | n <;> cases hit

#print axioms fifo_delivery
#print axioms ordered_delivery
#print axioms recurring_sends
#print axioms recurring_decisions
#print axioms no_finite_all_initialized
#print axioms missing_init_no_decision
#print axioms fair_network_progress
#print axioms duplicate_pending
#print axioms singleton_stop
#print axioms idle_fair
#print axioms extra_without_init

end DistributedAlgorithms.IOA.FairNetworkProgress.Checks
