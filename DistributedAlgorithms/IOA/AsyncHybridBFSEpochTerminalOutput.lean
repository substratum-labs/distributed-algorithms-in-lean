import DistributedAlgorithms.IOA.AsyncHybridBFSEpochTerminalDelivery

namespace DistributedAlgorithms.HybridBFS.Epochs

open IOA
open AsyncSpanningTree (Wiring)
open LayeredBFS (frontier)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {width : Nat}
variable {r : Path (Config Node Edge) (Act Node Edge)}

private theorem receive_returned_retained {i : Node} {e : Edge} {p : Packet} {s : Local Edge}
    (returned : (receivePacket G root width i e p s).returned = true) :
    s.returned = true := by
  by_cases inactive : (s.core.stopped || s.finished) = true
  · simpa [receivePacket,inactive] using returned
  · obtain ⟨tag,body⟩ := p
    cases body with
    | ack bit => by_cases same : tag = s.epoch <;> simpa [receivePacket,inactive,same] using returned
    | finish =>
      by_cases accept : i ≠ root ∧ s.epoch = tag ∧ s.core.search.work.parent = some e ∧ localDrained G i s <;>
        simpa [receivePacket,inactive,accept,finishHere] using returned
    | work job =>
      by_cases same : tag = s.epoch
      · simpa [receivePacket,inactive,same,acceptWork] using returned
      · by_cases fresh : s.epoch < tag ∧ i ≠ root ∧ localDrained G i s
        · simp [receivePacket,inactive,same,fresh,acceptWork,reset] at returned
        · simpa [receivePacket,inactive,same,fresh] using returned

private theorem local_returned_origin {s t : Local Edge} {i : Node} {a : Act Node Edge}
    (step : localStep G root width i s a t) (returned : t.returned = true) :
    s.returned = true ∨ ∃ d, a = .respond i d := by
  cases a with
  | invoke _ x => exact x.elim
  | stop => obtain ⟨_,rfl⟩ := step; exact Or.inl returned
  | respond j d => exact Or.inr ⟨d,by rw [step.1]⟩
  | receive e p =>
    obtain ⟨_,rfl⟩ := step
    exact Or.inl (receive_returned_retained returned)
  | internal j c =>
    cases c with
    | advance => obtain ⟨_,_,_,_,_,_,_,rfl⟩ := step; contradiction
    | finish => obtain ⟨_,_,_,_,_,_,_,rfl⟩ := step; exact Or.inl returned
    | block | close => obtain ⟨_,_,_,_,rfl⟩ := step; exact Or.inl returned
  | send e p =>
    obtain ⟨_,_,step⟩ := step
    obtain ⟨tag,body⟩ := p
    cases body with
    | finish => obtain ⟨_,_,_,rfl⟩ := step; exact Or.inl returned
    | ack bit => obtain ⟨_,_,_,_,rfl⟩ := step; exact Or.inl returned
    | work job => obtain ⟨_,_,_,rfl⟩ := step; exact Or.inl returned

theorem returned_has_output (run : r.IsExecution (network G root width)) (n : Nat) (i : Node)
    (returned : (node (r.stateAt n) i).returned = true) :
    ∃ k < n, ∃ d t, r.events.get? k = some (.respond i d,t) := by
  induction n with
  | zero =>
    have init : node (r.stateAt 0) i = initial G root i := run.1 (.inl i)
    rw [init] at returned
    contradiction
  | succ n ih =>
    cases hit : r.events.get? n with
    | none =>
      have earlier := ih (by simpa [Path.stateAt,hit] using returned)
      obtain ⟨k,before,d,t,had⟩ := earlier
      exact ⟨k,before.trans (Nat.lt_succ_self _),d,t,had⟩
    | some event =>
      obtain ⟨a,t⟩ := event
      have move := run.2 _ _ _ hit
      rw [Path.poststate hit] at returned
      by_cases here : actor G a = i
      · have physical := actor_step move
        rw [here] at physical
        rcases local_returned_origin physical returned with before | ⟨d,actual⟩
        · obtain ⟨k,earlier,d,s,had⟩ := ih before
          exact ⟨k,earlier.trans (Nat.lt_succ_self _),d,s,had⟩
        · exact ⟨n,Nat.lt_succ_self _,d,t,actual ▸ hit⟩
      · rw [other_endpoint move here] at returned
        obtain ⟨k,earlier,d,s,had⟩ := ih returned
        exact ⟨k,earlier.trans (Nat.lt_succ_self _),d,s,had⟩

theorem no_output_before_finish_boundary (run : r.IsExecution (network G root width))
    {n k : Nat} (cut : ClosedCut G root (r.stateAt n)) (before : k ≤ n)
    {i : Node} {d : Nat} {t : Config Node Edge} (output : r.events.get? k = some (.respond i d,t)) :
    False := by
  obtain ⟨_,j,earlier,s,rootFinish⟩ := actual_output_after_root_finish run output
  have complete := root_finished_after_finish run rootFinish
  have already := finished_persists run ((Nat.succ_le_of_lt earlier).trans before) complete
  rw [cut.unfinished] at already
  contradiction

theorem terminal_returned_persists (run : r.IsExecution (network G root width)) (noStops : NoStops r)
    {n m k : Nat} {t : Config Node Edge} (finish : r.events.get? n = some (.internal root .finish,t))
    (cut : ClosedCut G root (r.stateAt n)) (after : n < m) (later : m ≤ k)
    {i : Node} (returned : (node (r.stateAt m) i).returned = true) :
    (node (r.stateAt k) i).returned = true := by
  induction k, later using Nat.le_induction with
  | base => exact returned
  | succ k later ih =>
    cases hit : r.events.get? k with
    | none => simpa [Path.stateAt,hit] using ih
    | some event =>
      obtain ⟨a,u⟩ := event
      rw [Path.poststate hit]
      have move := run.2 _ _ _ hit
      have kind := terminal_step_kind (terminal_from_root_finish run noStops finish cut k (after.trans_le later))
        move (fun j same => noStops _ j _ (same ▸ hit))
      by_cases here : actor G a = i
      · subst i
        cases kind with
        | send e tag post => change (node u (G.source e)).returned = _; rw [post]; exact ih
        | receive e tag post =>
          change (node u (G.target e)).returned = _
          rcases post with same | marked
          · rw [same]; exact ih
          · rw [marked]; exact ih
        | respond i d known fresh post => change (node u i).returned = _; rw [post]
      · rwa [other_endpoint move here]

variable [Countable Node] [Countable Edge]

/-- Once an actually labeled vertex has received finish, the fair output
task eventually returns exactly its frozen distance. -/
theorem labeled_vertex_eventually_outputs (fair : r.IsFairExecution (tasks G root width))
    (noStops : NoStops r) {n : Nat} (completed : finishedAt r G root n) {i : Node} {d : Nat}
    (known : (node (r.stateAt n) i).core.search.work.distance = some d) :
    ∃ k > n, ∃ t, r.events.get? k = some (.respond i d,t) := by
  classical
  obtain ⟨m,after,done⟩ := every_labeled_vertex_finishes fair noStops completed known
  obtain ⟨⟨t,finish⟩,snapshot,cut,running,epochs⟩ := completed
  have correct (k : Nat) (afterFinish : n < k) {value : Nat} {post : Config Node Edge}
      (hit : r.events.get? k = some (.respond i value,post)) : value = d := by
    have output := (actual_output_after_root_finish fair.1 hit).1
    rw [(terminal_from_root_finish fair.1 noStops finish cut k afterFinish).core,known] at output
    exact (Option.some.inj output).symm
  by_contra missing
  let c : (tasks G root width).Task := ⟨.inl i,.inr (.inr (.inr (.inr ())))⟩
  let family := PointToPoint.localTasks (endpoints G root width) (processTasks G root width)
  have enabled (k : Nat) (later : m ≤ k) : (tasks G root width).Enabled c (r.stateAt k) := by
    have terminal := terminal_from_root_finish fair.1 noStops finish cut k (after.trans_le later)
    have active : (node (r.stateAt k) i).core.stopped = false := by rw [terminal.core]; exact running i
    have atDepth : (node (r.stateAt k) i).core.search.work.distance = some d := by rwa [terminal.core]
    have stillDone := finished_persists fair.1 later done
    have fresh : (node (r.stateAt k) i).returned = false := by
      cases returned : (node (r.stateAt k) i).returned
      · rfl
      · obtain ⟨j,before,value,s,hit⟩ := returned_has_output fair.1 k i returned
        by_cases prior : j ≤ n
        · exact (no_output_before_finish_boundary fair.1 cut prior hit).elim
        · have late : n < j := Nat.lt_of_not_ge prior
          have same := correct j late hit
          exact (missing ⟨j,late,s,by simpa only [same] using hit⟩).elim
    let post : Local Edge := {node (r.stateAt k) i with returned := true}
    have move : localStep G root width i (node (r.stateAt k) i) (.respond i d) post :=
      ⟨rfl,active,stillDone,fresh,atDepth,rfl⟩
    have member : (processTasks G root width i).member (.inr (.inr (.inr (.inr ())))) (.respond i d) := by
      simp [processTasks,taskOf]
    exact (family_task_enabled_iff (PointToPoint.compatible (endpoints G root width)) family
      (r.stateAt k) (.inl i) (.inr (.inr (.inr (.inr ()))))).mpr ⟨.respond i d,post,member,move⟩
  rcases fair.2 c with occurs | off
  · obtain ⟨k,later,a,u,hit,member⟩ := occurs m
    change taskOf G i a = some (.inr (.inr (.inr (.inr ())))) at member
    cases a with
    | invoke _ x => exact x.elim
    | stop | receive => contradiction
    | internal j cmd => by_cases here : j = i <;> simp [taskOf,here] at member
    | send e p =>
      obtain ⟨tag,body⟩ := p
      cases body <;> by_cases here : G.source e = i <;> simp [taskOf,here] at member
    | respond j value =>
      by_cases here : j = i
      · subst j
        have same := correct k (after.trans_le later) hit
        exact missing ⟨k,after.trans_le later,u,by simpa only [same] using hit⟩
      · simp [taskOf,here] at member
  · obtain ⟨k,later,disabled⟩ := off m
    exact disabled (enabled k later)

omit [Countable Node] [Countable Edge] in
theorem no_second_terminal_output (run : r.IsExecution (network G root width)) (noStops : NoStops r)
    {n j k : Nat} (completed : finishedAt r G root n)
    {i : Node} {d d' : Nat} {s t : Config Node Edge} (earlier : j < k)
    (a : r.events.get? j = some (.respond i d,s)) (b : r.events.get? k = some (.respond i d',t)) :
    False := by
  obtain ⟨⟨u,finish⟩,snapshot,cut,running,epochs⟩ := completed
  have after : n < j := Nat.lt_of_not_ge (fun old => no_output_before_finish_boundary run cut old a)
  have firstStep : localStep G root width i (node (r.stateAt j) i) (.respond i d) (node s i) :=
    actor_step (run.2 _ _ _ a)
  have first : (node (r.stateAt (j+1)) i).returned = true := by
    rw [Path.poststate a,firstStep.2.2.2.2.2]
  have remains := terminal_returned_persists run noStops finish cut (after.trans (Nat.lt_succ_self j)) earlier first
  have secondStep : localStep G root width i (node (r.stateAt k) i) (.respond i d') (node t i) :=
    actor_step (run.2 _ _ _ b)
  rw [secondStep.2.2.2.1] at remains
  contradiction

variable [Fintype Node] [Fintype Edge]

/-- The composed protocol returns the exact minimum-hop distance once at
each reachable process. A return at an unreachable process is impossible. -/
theorem fair_hybrid_bfs_correct (fair : r.IsFairExecution (tasks G root width))
    (noStops : NoStops r) (positive : 0 < width) :
    ∃ n, finishedAt r G root n ∧
      (∀ i d, i ∈ frontier G root d ↔ ∃ k > n, ∃ t, r.events.get? k = some (.respond i d,t)) ∧
      ∀ i j k d d' s t, r.events.get? j = some (.respond i d,s) →
        r.events.get? k = some (.respond i d',t) → j = k := by
  obtain ⟨n,completed⟩ := fair_hybrid_root_finishes fair noStops positive
  refine ⟨n,completed,?_,?_⟩
  · intro i d
    constructor
    · intro exactDepth
      exact labeled_vertex_eventually_outputs fair noStops completed ((completed.2.1.1 i d).mpr exactDepth)
    · rintro ⟨k,after,t,output⟩
      obtain ⟨⟨s,finish⟩,snapshot,cut,running,epochs⟩ := completed
      have known := (actual_output_after_root_finish fair.1 output).1
      rw [(terminal_from_root_finish fair.1 noStops finish cut k after).core] at known
      exact (snapshot.1 i d).mp known
  · intro i j k d d' s t a b
    rcases Nat.lt_trichotomy j k with earlier | same | later
    · exact (no_second_terminal_output fair.1 noStops completed earlier a b).elim
    · exact same
    · exact (no_second_terminal_output fair.1 noStops completed later b a).elim


end DistributedAlgorithms.HybridBFS.Epochs

