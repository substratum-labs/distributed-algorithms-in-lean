import DistributedAlgorithms.IOA.ProcessChannelSafety
import DistributedAlgorithms.IOA.FairProjection

/-! Lynch, Example 8.3.3 (p. 215). Fair executions of the product of Example 8.2.1,
on pp. 209–210. Each FIFO carries process values and arbitrary extra letters.
An occurrence is numbered among all messages on its own FIFO. -/
namespace DistributedAlgorithms.IOA.FairNetworkProgress

open ProcessChannelSafety
open DecisionNetwork (Channel)

variable {I V E Y : Type} [DecidableEq I] [Fintype I]
abbrev Label (I V E Y : Type) := Action I V E Y
abbrev State (I V E : Type) := (c : Component I) → LocalState V E c
local notation "Act" => Label I V E Y
local notation "St" => State I V E

/-- Classify controlled labels by directed edge and port, or by deciding process. -/
def classOf : Act → Option (DecisionNetwork.Task I)
  | .init .. => none
  | .send e (.inl _) => some (.send e)
  | .send _ (.inr _) => none
  | .receive e _ => some (.deliver e)
  | .decide i _ => some (.decide i)

/-- At each component retain precisely the nonempty classes it owns. -/
def localTasks (f : (I → V) → Y) (c : Component I) :
    TaskPartition (family (E := E) f c) where
  Task := {g : DecisionNetwork.Task I // ∃ a : Act, producer a = some c ∧ classOf a = some g}
  member g a := producer a = some c ∧ classOf a = some g.val
  nonempty g := g.property
  covers a := by
    have controlled : LocallyControlled (family f c) a ↔ producer a = some c := by
      simp only [LocallyControlled, family_role, interface]
      split <;> simp_all
      split <;> simp
    rw [controlled]
    refine ⟨fun h => ?_, fun ⟨_, h, _⟩ => h⟩
    have tagged : ∃ g, classOf a = some g := by
      cases a with
      | send _ m => cases m <;> simp_all [producer, classOf]
      | _ => simp_all [producer, classOf]
    obtain ⟨g,hg⟩ := tagged
    exact ⟨⟨g, a, h, hg⟩, h, hg⟩
  disjoint := fun h k => Subtype.ext (Option.some.inj (h.2.symm.trans k.2))

abbrev tasks (f : (I → V) → Y) : TaskPartition (network (E := E) f) :=
  familyTaskPartition (compatible f) (localTasks f)

variable {f : (I → V) → Y} [values : Nonempty V]

def sendTask (f : (I → V) → Y) (e : Channel I) : (tasks (E := E) f).Task :=
  ⟨.inl e.val.1, .send e, .send e (.inl (Classical.choice ‹Nonempty V›)), rfl, rfl⟩

/-- The message witnesses that the edge has a receive action. The FIFO and edge
identify the task, so every witness gives the same task. -/
def receiveTask (f : (I → V) → Y) (e : Channel I) (m : V ⊕ E) : (tasks (E := E) f).Task :=
  ⟨.inr e, .deliver e, .receive e m, rfl, rfl⟩

def decisionTask (f : (I → V) → Y) (i : I) : (tasks (E := E) f).Task :=
  ⟨.inl i, .decide i, .decide i (f fun _ => Classical.choice ‹Nonempty V›), rfl, rfl⟩

def Filled (s : St) (i j : I) := ∃ v, s (.inl i) j = some v

private theorem send_enabled {s : St} {e : Channel I} (h : Filled s e.val.1 e.val.1) :
    (tasks f).Enabled (sendTask f e) s := by
  obtain ⟨v,h⟩ := h
  exact (family_task_enabled_iff ..).2
    ⟨.send e (.inl v), _, ⟨rfl,rfl⟩, ProcessStep.send e rfl v h⟩

omit values in
private theorem receive_enabled {s : St} {e : Channel I} (witness : V ⊕ E) (h : s (.inr e) ≠ []) :
    (tasks f).Enabled (receiveTask f e witness) s := by
  cases eq : s (.inr e) with
  | nil => exact (h eq).elim
  | cons m tail =>
    exact (family_task_enabled_iff ..).2 ⟨.receive e m, tail, ⟨rfl,rfl⟩,
      (.receive, m), by simp [port], rfl, eq⟩

private theorem decide_enabled {s : St} {i : I} (h : ∀ j, Filled s i j) :
    (tasks f).Enabled (decisionTask f i) s :=
  (family_task_enabled_iff ..).2 ⟨.decide i (f fun j => (h j).choose), _, ⟨rfl,rfl⟩,
    ProcessStep.decide _ (fun j => (h j).choose_spec)⟩

omit [Nonempty V]

variable {s t : State I V E} {a : Label I V E Y}

private theorem process_part (step : (network f).step s a t) (i : I) :
    ProcessStep f i (s (.inl i)) a (t (.inl i)) ∨ t (.inl i) = s (.inl i) := by
  have h := step.2 (.inl i)
  unfold Participates at h
  split at h
  · exact Or.inr h
  · exact Or.inl h

private theorem process_step_of_present (step : (network f).step s a t) (i : I)
    (present : (interface (.inl i)).role a ≠ .absent) :
    ProcessStep f i (s (.inl i)) a (t (.inl i)) := by
  have h := step.2 (.inl i)
  rw [Participates, ite_eq_right (family_role f _ ▸ present)] at h
  exact h

private theorem filled_step (step : (network f).step s a t) {i j : I}
    (h : Filled s i j) : Filled t i j := by
  rcases process_part step i with localStep | stay
  · obtain ⟨v,h⟩ := h
    unfold Filled
    generalize hs : s (.inl i) = u at localStep h
    generalize ht : t (.inl i) = w at localStep ⊢
    cases localStep with
    | init | receive =>
      unfold Function.update
      split <;> simp_all
    | send | decide => exact ⟨v,h⟩
  · simpa [Filled, stay] using h

abbrev queue (s : St) (e : Channel I) : List (V ⊕ E) := s (.inr e)

/-- Exact one-step conservation on a global link, including stuttering coordinates. -/
private theorem queue_step (step : (network f).step s a t) (e : Channel I) :
    queue s e ++ (sent e a).toList = (received e a).toList ++ queue t e := by
  have h := step.2 (.inr e)
  unfold Participates at h
  split at h
  · rename_i absent
    rw [family_role] at absent
    have stay : queue t e = queue s e := h
    rw [stay]
    cases a with
    | init | decide => simp [sent, received]
    | send d m | receive d m =>
      by_cases eq : d = e
      · subst d
        cases m <;> simp_all [interface, producer, listener]
      · simp [sent, received, eq]
  · have eq := queue_balance (Execution.cons h (.nil _) :
        Execution (fifo e) (queue s e) [a] (queue t e))
    cases hs : sent e a <;> cases hr : received e a <;>
      simpa [List.filterMap_cons, hs, hr] using eq

variable {r : Path (State I V E) (Label I V E Y)}

def At (r : Path St Act) (n : Nat) (a : Act) := ∃ t, r.events.get? n = some (a,t)

private theorem persists {P : St → Prop} (legal : r.Legal (network f))
    (closed : ∀ {s a t}, (network f).step s a t → P s → P t)
    {n m} (le : n ≤ m) (h : P (r.stateAt n)) : P (r.stateAt m) := by
  induction le with
  | refl => exact h
  | @step m _ ih =>
    cases he : r.events.get? m with
    | none => simpa [Path.stateAt, he] using ih
    | some ev =>
      obtain ⟨a,t⟩ := ev
      simpa [Path.stateAt, he] using closed (legal _ a t he) ih

private theorem often_of_enabled (fair : r.Fair (tasks f)) (c : (tasks f).Task)
    {n} (on : ∀ m ≥ n, (tasks f).Enabled c (r.stateAt m)) :
    UnboundedlyOften (r.TaskOccurs (tasks f) c) := by
  rcases fair c with acts | disabled
  · exact acts
  · obtain ⟨m,le,off⟩ := disabled n
    exact (off (on m le)).elim

/-- Selected labels strictly before a global boundary, in execution order. -/
def history (r : Path St Act) (g : Act → Option M) : Nat → List M
  | 0 => []
  | n+1 => history r g n ++ ((r.events.get? n).bind (fun ev => g ev.1)).toList

omit [DecidableEq I] [Fintype I] in
private theorem history_prefix (g : Act → Option M) {n m} (le : n ≤ m) :
    history r g n <+: history r g m := by
  induction le with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (List.prefix_append ..)

private theorem balance (run : r.IsExecution (network f)) (e : Channel I) (n : Nat) :
    history r (sent e) n = history r (received e) n ++ queue (r.stateAt n) e := by
  induction n with
  | zero => exact (run.1 (.inr e) : queue r.start e = []).symm
  | succ n ih =>
    cases he : r.events.get? n with
    | none => simpa [history, Path.stateAt, he] using ih
    | some ev =>
      obtain ⟨a,t⟩ := ev
      simpa [history, Path.stateAt, he, ih, List.append_assoc] using
        congrArg (history r (received e) n ++ ·) (queue_step (run.2 _ _ _ he) e)

private theorem select_receive {c : Act} {e : Channel I} {witness : V ⊕ E}
    (h : (tasks f).member (receiveTask f e witness) c) : ∃ m, c = .receive e m := by
  have eq := h.2
  cases c with
  | send _ m => cases m <;> cases eq
  | _ => simp_all [classOf, receiveTask, DecisionNetwork.Task.deliver]

private theorem receive_growth (e : Channel I) (witness : V ⊕ E)
    (acts : UnboundedlyOften (r.TaskOccurs (tasks f) (receiveTask f e witness))) (k : Nat) :
    ∃ n, k ≤ (history r (received e) n).length := by
  induction k with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨n,hn⟩ := ih
    obtain ⟨j,le,a,t,hit,member⟩ := acts n
    obtain ⟨m,rfl⟩ := select_receive member
    have before := (history_prefix (r := r) (received e) le).length_le
    exact ⟨j+1, by simp [history,hit,received]; omega⟩

omit [DecidableEq I] [Fintype I] in
private theorem history_occurrence (g : Act → Option M) {k : Nat} {v : M} (n : Nat)
    (hit : (history r g n)[k]? = some v) :
    ∃ j < n, ∃ a, At r j a ∧ g a = some v ∧ (history r g j).length = k := by
  induction n with
  | zero => simp [history] at hit
  | succ n ih =>
    by_cases earlier : k < (history r g n).length
    · rw [history, List.getElem?_append_left earlier] at hit
      obtain ⟨j,lt,h⟩ := ih hit
      exact ⟨j, by omega, h⟩
    · rw [history, List.getElem?_append_right (by omega)] at hit
      cases he : r.events.get? n with
      | none => simp [he] at hit
      | some ev =>
        obtain ⟨a,t⟩ := ev
        cases hg : g a with
        | none => simp [he,hg] at hit
        | some w =>
          have bound := (List.getElem?_eq_some_iff.mp hit).1
          simp [he,hg] at bound
          obtain rfl : k = (history r g n).length := by omega
          simp [he,hg] at hit
          exact ⟨n, by omega, a, ⟨t,he⟩, by simp [hg,hit], rfl⟩

/-- Each send has a strictly later receive with its value and its ordinal on the link.
Two equal-valued sends at distinct positions therefore require distinct ordered receives. -/
theorem fifo_delivery (run : r.IsFairExecution (tasks f)) {e : Channel I} {n m}
    (send : At r n (.send e m)) :
    ∃ j > n, At r j (.receive e m) ∧
      (history r (received e) j).length = (history r (sent e) n).length := by
  obtain ⟨t,hit⟩ := send
  let k := (history r (sent e) n).length
  have atSend : (history r (sent e) (n+1))[k]? = some m := by simp [history,hit,sent,k]
  have later : ∃ b ≥ n+1, k < (history r (received e) b).length := by
    rcases run.2 (receiveTask f e m) with acts | disabled
    · obtain ⟨b,hb⟩ := receive_growth e m acts (k+1)
      exact ⟨max b (n+1), Nat.le_max_right .., lt_of_lt_of_le hb
        (history_prefix (r := r) (received e) (Nat.le_max_left b (n+1))).length_le⟩
    · obtain ⟨b,le,off⟩ := disabled (n+1)
      have empty : queue (r.stateAt b) e = [] := by
        by_contra ne
        exact off (receive_enabled m ne)
      have eq := balance run.1 e b
      rw [empty,List.append_nil] at eq
      exact ⟨b,le, eq ▸ lt_of_lt_of_le (List.getElem?_eq_some_iff.mp atSend).1
        (history_prefix (r := r) (sent e) le).length_le⟩
  obtain ⟨b,le,lt⟩ := later
  obtain ⟨tail,ext⟩ := history_prefix (r := r) (sent e) le
  have atB : (history r (sent e) b)[k]? = some m := by
    rw [← ext,List.getElem?_append_left (List.getElem?_eq_some_iff.mp atSend).1]
    exact atSend
  rw [balance run.1 e b, List.getElem?_append_left lt] at atB
  obtain ⟨j,_,a,hj,sel,rank⟩ := history_occurrence (received e) b atB
  have isReceive : a = .receive e m := by
    cases a <;> simp_all [received]
  refine ⟨j, ?_, isReceive ▸ hj, rank⟩
  by_contra! early
  have ne : j ≠ n := by
    rintro rfl
    obtain ⟨u,hu⟩ := hj
    simp [hit,isReceive] at hu
  have hlen := (history_prefix (r := r) (received e) (show j+1 ≤ n by omega)).length_le
  have hbal := congrArg List.length (balance run.1 e n)
  obtain ⟨u,hu⟩ := hj
  simp [history,hu,isReceive,received,rank] at hlen
  simp [k] at hlen
  simp at hbal
  omega

/-- Reading two sends in strict order gives receives in strict order, including
when both sends carry the same value. -/
theorem ordered_delivery (run : r.IsFairExecution (tasks f)) {e : Channel I} {n₁ n₂ x y}
    (order : n₁ < n₂) (first : At r n₁ (.send e x)) (second : At r n₂ (.send e y)) :
    ∃ j₁ > n₁, ∃ j₂ > n₂, j₁ < j₂ ∧ At r j₁ (.receive e x) ∧ At r j₂ (.receive e y) := by
  obtain ⟨j₁,after₁,recv₁,rank₁⟩ := fifo_delivery run first
  obtain ⟨j₂,after₂,recv₂,rank₂⟩ := fifo_delivery run second
  refine ⟨j₁,after₁,j₂,after₂,?_,recv₁,recv₂⟩
  by_contra! reversed
  have before := (history_prefix (r := r) (received e) reversed).length_le
  rw [rank₁,rank₂] at before
  obtain ⟨t,hit⟩ := first
  have after := (history_prefix (r := r) (sent e) (show n₁+1 ≤ n₂ from order)).length_le
  simp [history,hit,sent] at after
  omega

def Initialized (r : Path St Act) (i : I) := ∃ n v, At r n (.init i v)

private theorem init_fills {i : I} {v : V} (step : (network f).step s (.init i v) t) :
    Filled t i i := by
  have h := process_step_of_present step i (by simp [interface,producer,listener])
  generalize hs : s (.inl i) = u at h
  unfold Filled
  generalize ht : t (.inl i) = w at h ⊢
  cases h
  exact ⟨_,Function.update_self ..⟩

private theorem receive_fills {e : Channel I} {v : V}
    (step : (network f).step s (.receive e (.inl v)) t) : Filled t e.val.2 e.val.1 := by
  have h := process_step_of_present step e.val.2 (by simp [interface,producer,listener])
  generalize hs : s (.inl e.val.2) = u at h
  unfold Filled
  generalize ht : t (.inl e.val.2) = w at h ⊢
  cases h
  exact ⟨_,Function.update_self ..⟩

private theorem own_eventually (run : r.IsExecution (network f)) {i : I}
    (init : Initialized r i) : ∃ n, Filled (r.stateAt n) i i := by
  obtain ⟨n,v,t,hit⟩ := init
  exact ⟨n+1, by simpa only [Path.stateAt, hit] using init_fills (run.2 n _ t hit)⟩

/-- Once its source has an input, a directed link sends a process value beyond every boundary. -/
theorem recurring_sends (run : r.IsFairExecution (tasks f)) (e : Channel I)
    (init : Initialized r e.val.1) :
    UnboundedlyOften (fun n => ∃ v, At r n (.send e (.inl v))) := by
  let _ : Nonempty V := ⟨init.choose_spec.choose⟩
  obtain ⟨n,own⟩ := own_eventually run.1 init
  have acts := often_of_enabled run.2 (sendTask f e) (n := n) (fun _ le =>
    send_enabled (persists run.1.2 (fun st => filled_step st) le own))
  intro b
  obtain ⟨j,le,a,t,hit,mem⟩ := acts b
  have eq := mem.2
  refine ⟨j,le,?_⟩
  cases a with
  | send d m =>
    cases m with
    | inl v =>
      obtain rfl : d = e := by simpa [classOf,sendTask,DecisionNetwork.Task.send] using eq
      exact ⟨v,t,hit⟩
    | inr => cases eq
  | _ => cases eq

private theorem slot_eventually (run : r.IsFairExecution (tasks f)) (i j : I)
    (init : Initialized r j) : ∃ n, Filled (r.stateAt n) i j := by
  by_cases eq : j = i
  · subst j
    exact own_eventually run.1 init
  let e : Channel I := ⟨(j,i),eq⟩
  obtain ⟨n,_,v,send⟩ := recurring_sends run e init 0
  obtain ⟨m,_,⟨t,hit⟩,_⟩ := fifo_delivery run send
  exact ⟨m+1, by simpa only [Path.stateAt,hit] using receive_fills (run.1.2 m _ t hit)⟩

/-- Finitely many slot-filling boundaries have a common upper bound. After it the
decision task stays enabled through every overwrite, send, and decision. -/
theorem recurring_decisions (run : r.IsFairExecution (tasks f)) (init : ∀ j, Initialized r j)
    (i : I) : UnboundedlyOften (fun n => ∃ y, At r n (.decide i y)) := by
  let _ : Nonempty V := ⟨(init i).choose_spec.choose⟩
  choose b filled using fun j => slot_eventually run i j (init j)
  have acts := often_of_enabled run.2 (decisionTask f i) (n := Finset.univ.sup b)
    (fun _ le => decide_enabled (fun j => persists run.1.2 (fun st => filled_step st)
      ((Finset.le_sup (f := b) (Finset.mem_univ j)).trans le) (filled j)))
  intro cutoff
  obtain ⟨n,le,a,t,hit,mem⟩ := acts cutoff
  have eq := mem.2
  refine ⟨n,le,?_⟩
  cases a with
  | decide j y =>
    obtain rfl : j = i := by simpa [classOf,decisionTask,DecisionNetwork.Task.decide] using eq
    exact ⟨y,t,hit⟩
  | send _ m => cases m <;> cases eq
  | _ => cases eq

/-- For a nonempty population, every all-initialized fair execution is infinite,
including the one-process case where there are no links. -/
theorem no_finite_all_initialized [Nonempty I] (run : r.IsFairExecution (tasks f))
    (init : ∀ i, Initialized r i) (xs) : r.events ≠ Word.ofList xs := by
  intro finite
  obtain ⟨n,le,y,t,hit⟩ := recurring_decisions run init (Classical.choice ‹Nonempty I›) xs.length
  simp [finite, Word.ofList,List.getElem?_eq_none le] at hit

/-- While an init is missing, its column stays empty. Its outgoing FIFOs can
carry extra letters throughout, but cannot contain any process value. -/
private def Missing (s : St) (j : I) : Prop :=
  (∀ i, s (.inl i) j = none) ∧ ∀ e : Channel I, e.val.1 = j → ∀ v : V, Sum.inl v ∉ queue s e

private theorem send_guard {e : Channel I} {v : V}
    (step : (network f).step s (.send e (.inl v)) t) :
    s (.inl e.val.1) e.val.1 = some v := by
  have h := process_step_of_present step e.val.1 (by simp [interface,producer])
  generalize ht : t (.inl e.val.1) = w at h
  cases h with
  | send _ _ _ own => exact own

private theorem missing_step {j : I} (old : Missing s j) (step : (network f).step s a t)
    (skip : ∀ v, a ≠ .init j v) : Missing t j := by
  have excluded (e : Channel I) (src : e.val.1 = j) (v : V) :
      Sum.inl v ∉ (received e a).toList ++ queue t e := by
    rw [← queue_step step e, List.mem_append]
    rintro (queued | appended)
    · exact old.2 e src v queued
    · cases a with
      | send d m =>
        by_cases eq : d = e
        · subst d
          obtain rfl : Sum.inl v = m := by simpa [sent] using appended
          have own := send_guard step
          rw [src, old.1] at own
          contradiction
        · simp [sent, eq] at appended
      | _ => cases appended
  refine ⟨fun i => ?_, fun e src v mem => excluded e src v (List.mem_append_right _ mem)⟩
  rcases process_part step i with h | stay
  · have prev := old.1 i
    generalize hs : s (.inl i) = u at h prev
    generalize ht : t (.inl i) = w at h ⊢
    cases h with
    | init v =>
      have ne : j ≠ i := by rintro rfl; exact skip v rfl
      exact (Function.update_of_ne ne _ _).trans prev
    | receive e _ v =>
      have ne : j ≠ e.val.1 := by
        intro eq
        exact excluded e eq.symm v (by simp [received])
      exact (Function.update_of_ne ne _ _).trans prev
    | send | decide => exact prev
  · rw [stay,old.1]

/-- An absent input prevents every decision, already on ordinary initialized executions. -/
theorem missing_init_no_decision (run : r.IsExecution (network f)) {j : I}
    (missing : ¬ Initialized r j) (n : Nat) (i : I) (y : Y) : ¬ At r n (.decide i y) := by
  have inv (b : Nat) : Missing (r.stateAt b) j := by
    induction b with
    | zero =>
      exact ⟨fun k => congrFun (run.1 (.inl k) : r.start (.inl k) = fun _ => none) j,
        fun e _ v => by simp [queue, show r.start (.inr e) = [] from run.1 (.inr e), Path.stateAt]⟩
    | succ b ih =>
      cases he : r.events.get? b with
      | none => simpa [Path.stateAt,he] using ih
      | some ev =>
        obtain ⟨a,t⟩ := ev
        simpa [Path.stateAt,he] using missing_step ih (run.2 b a t he)
          (fun v eq => missing ⟨b,v,t,eq ▸ he⟩)
  rintro ⟨t,hit⟩
  have h := process_step_of_present (run.2 n _ t hit) i (by simp [interface,producer])
  have absent := (inv n).1 i
  generalize hs : (r.stateAt n) (.inl i) = u at h absent
  generalize ht : t (.inl i) = w at h
  cases h with
  | decide x full => simp [full] at absent

/-- Example 8.3.3 on the inherited family partition, for either shape of event word. -/
theorem fair_network_progress (run : r.IsFairExecution (tasks f)) :
    (∀ e n m, At r n (.send e m) → ∃ j > n, At r j (.receive e m) ∧
      (history r (received e) j).length = (history r (sent e) n).length) ∧
    ((∀ i, Initialized r i) →
      (∀ e, UnboundedlyOften (fun n => ∃ v, At r n (.send e (.inl v)))) ∧
      (∀ i, UnboundedlyOften (fun n => ∃ y, At r n (.decide i y)))) ∧
    ((∃ j, ¬ Initialized r j) → ∀ n i y, ¬ At r n (.decide i y)) :=
  ⟨fun _ _ _ => fifo_delivery run,
   fun init => ⟨fun e => recurring_sends run e (init _), recurring_decisions run init⟩,
   fun ⟨_, missing⟩ => missing_init_no_decision run.1 missing⟩

end DistributedAlgorithms.IOA.FairNetworkProgress
