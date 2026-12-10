import DistributedAlgorithms.IOA.AsyncHybridBFSRegistrationSafety

namespace DistributedAlgorithms.HybridBFS.Registration

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {oldParent : Node → Option Edge} {registered : Edge → Bool}

def processTasks [Countable Edge] (i : Node) : TaskPartition (process G oldParent registered i) where
  Task := {e : Edge // G.source e = i}
  member port a := match a with
    | .send e _ => e = port.val
    | _ => False
  nonempty port := ⟨.send port.val false,rfl⟩
  covers a := by
    cases a with
    | respond _ x | internal _ x => exact x.elim
    | stop | receive | invoke =>
      simp [LocallyControlled,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener]
      split <;> simp
    | send e m =>
      by_cases here : G.source e = i
      · simp [LocallyControlled,process,PointToPoint.role,PointToPoint.control,here]
      · simp [LocallyControlled,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener,here]
  disjoint := by
    intro c d a hc hd
    cases a with
    | send e _ => exact Subtype.ext (hc.symm.trans hd)
    | invoke | stop | receive | respond | internal => exact hc.elim

abbrev tasks [Countable Node] [Countable Edge] : TaskPartition (network G oldParent registered) :=
  PointToPoint.tasks (endpoints G oldParent registered) processTasks

omit [DecidableEq Node] [DecidableEq Edge] in
def portWork (G : Wiring Node Edge) (s : Config Node Edge) (e : Edge) : Nat :=
  2*((node s (G.source e)).pending e).length + (transit s e).length

/-- With no new parent choice, each communication on a port spends one
of its remaining physical send or delivery obligations. -/
theorem steady_port_work {s t : Config Node Edge} {a : Act Node Edge}
    (move : (network G oldParent registered).step s a t)
    (noChoice : ∀ i p, a ≠ .invoke i p) (e : Edge) :
    portWork G t e + (if channelPort a = some e then 1 else 0) = portWork G s e := by
  have action := actor_step move
  cases a with
  | invoke i p => exact (noChoice i p rfl).elim
  | internal _ x | respond _ x => exact x.elim
  | stop i =>
    obtain ⟨_,post⟩ := action
    simp only [actor] at post
    have same : node t (G.source e) = node s (G.source e) := by
      by_cases here : i = G.source e
      · rw [← here]
        exact post
      · exact other_node move here
    simp [portWork,channelPort,same,channel_unchanged move (by simp [channelPort])]
  | send d m =>
    obtain ⟨_,tail,head,post⟩ := action
    simp only [actor] at head post
    by_cases port : d = e
    · subst d
      simp [portWork,channelPort,post,head,sent_appends move,List.length_append]
      omega
    · unfold portWork
      rw [channel_unchanged move (by simp [channelPort,port])]
      by_cases sharedSource : G.source d = G.source e
      · rw [← sharedSource,post]
        simp [channelPort,port,Function.update_of_ne (Ne.symm port)]
      · simp [channelPort,port,other_node move sharedSource]
  | receive d m =>
    obtain ⟨_,post⟩ := action
    simp only [actor] at post
    have pending : (node t (G.source e)).pending = (node s (G.source e)).pending := by
      by_cases i : G.target d = G.source e
      · rw [← i,post]; rfl
      · rw [other_node move i]
    unfold portWork
    rw [pending]
    by_cases port : d = e
    · subst d
      rw [received_removes move]
      simp [channelPort,Nat.add_assoc]
    · rw [channel_unchanged move (by simp [channelPort,port])]
      simp [channelPort,port]

variable {r : Path (Config Node Edge) (Act Node Edge)}

omit [DecidableEq Node] in
def trafficOn (r : Path (Config Node Edge) (Act Node Edge)) (e : Edge) : Nat → Nat :=
  Word.rank fun k => (r.events.get? k).elim false (fun event => decide (channelPort event.1 = some e))

theorem registration_traffic_bound_after_choices
    (run : r.IsExecution (network G oldParent registered)) (cut : Nat)
    (noChoices : ∀ k ≥ cut, ∀ i p t, r.events.get? k ≠ some (.invoke i p,t)) (e : Edge) :
    ∀ k ≥ cut, trafficOn r e k + portWork G (r.stateAt k) e =
      trafficOn r e cut + portWork G (r.stateAt cut) e := by
  intro k later
  induction later with
  | refl => rfl
  | @step n after ih =>
    cases hit : r.events.get? n with
    | none => simpa [trafficOn,Word.rank,hit,Path.stateAt] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      have spend := steady_port_work (run.2 _ _ _ hit)
        (fun i p eqa => noChoices n after i p t (eqa ▸ hit)) e
      have count : trafficOn r e (n+1) = trafficOn r e n +
          (if channelPort a = some e then 1 else 0) := by simp [trafficOn,Word.rank,hit]
      rw [Path.poststate hit,count]
      omega

variable [Fintype Edge]

private theorem actual_registration_traffic_exhausts
    (run : r.IsExecution (network G oldParent registered)) (cut : Nat)
    (noChoices : ∀ k ≥ cut, ∀ i p t, r.events.get? k ≠ some (.invoke i p,t)) :
    ∃ quiet ≥ cut, ∀ k ≥ quiet, ∀ a t, r.events.get? k = some (a,t) → channelPort a = none := by
  classical
  have stable (e : Edge) : ∃ quiet, ∀ k ≥ quiet, (r.events.get? k).map (fun a => channelPort a.1) ≠
      some (some e) := by
    let count := trafficOn r e
    let bound := count cut + portWork G (r.stateAt cut) e
    have fits (k : Nat) : count k ≤ bound := by
      by_cases after : cut ≤ k
      · have budget := registration_traffic_bound_after_choices run cut noChoices e k after
        dsimp [count,bound]
        omega
      · exact (Word.rank_mono _ (Nat.le_of_lt (Nat.lt_of_not_ge after))).trans (Nat.le_add_right ..)
    let reached (n : Nat) := ∃ k, count k = n
    obtain ⟨k,top⟩ := Nat.findGreatest_spec (P := reached) (fits 0) ⟨0,rfl⟩
    refine ⟨k,?_⟩
    intro j after h
    cases hit : r.events.get? j with
    | none => simp [hit] at h
    | some event =>
      have which : channelPort event.1 = some e := by simpa [hit] using h
      have inc : count (j+1) = count j+1 := by simp [count,trafficOn,Word.rank,hit,which]
      have peak : count (j+1) ≤ count k := by
        rw [top]
        exact Nat.le_findGreatest (P := reached) (fits _) ⟨_,rfl⟩
      have mono : count k ≤ count j := Word.rank_mono _ after
      omega
  choose quiet finished using stable
  refine ⟨max cut (Finset.univ.sup quiet),le_max_left _ _,?_⟩
  intro k after a t hit
  cases atPort : channelPort a with
  | none => rfl
  | some e =>
    have beyond := (Finset.le_sup (f := quiet) (Finset.mem_univ e)).trans ((le_max_right cut _).trans after)
    exact (finished e k beyond (by simp [hit,atPort])).elim

variable [Countable Node] [Countable Edge]

/-- Once changes stop, weak fairness eventually drains both registration
queues. The reciprocal child flags are then ready for a later phase. -/
theorem fair_registration_drains
    (fair : r.IsFairExecution (tasks (G := G) (oldParent := oldParent) (registered := registered)))
    (cut : Nat) (noChoices : ∀ k ≥ cut, ∀ i p t, r.events.get? k ≠ some (.invoke i p,t)) :
    ∃ k ≥ cut, ∀ e, (node (r.stateAt k) (G.source e)).pending e = [] ∧ transit (r.stateAt k) e = [] := by
  obtain ⟨k,after,noTraffic⟩ := actual_registration_traffic_exhausts fair.1 cut noChoices
  have constant (j : Nat) (later : k ≤ j) : r.stateAt j = r.stateAt k := by
    induction later with
    | refl => rfl
    | @step n prev ih =>
      cases hit : r.events.get? n with
      | none => simpa [Path.stateAt,hit] using ih
      | some event =>
        obtain ⟨a,t⟩ := event
        have move := fair.1.2 _ _ _ hit
        have absent := noTraffic n prev a t hit
        rw [Path.poststate hit,← ih]
        cases a with
        | internal _ x | respond _ x => exact x.elim
        | send | receive => contradiction
        | invoke i p => exact (noChoices n (after.trans prev) i p t hit).elim
        | stop i =>
          obtain ⟨_,post⟩ := actor_step move
          simp only [actor] at post
          funext component
          cases component with
          | inl j =>
            change node t j = node (r.stateAt n) j
            by_cases here : i = j
            · subst j; exact post
            · exact other_node move here
          | inr e => exact channel_unchanged move (by simp [channelPort])
  let P := PointToPoint.localTasks (endpoints G oldParent registered) processTasks
  have disabled (c : (tasks (G := G) (oldParent := oldParent) (registered := registered)).Task) :
      ¬ tasks.Enabled c (r.stateAt k) := by
    intro enabled
    rcases fair.2 c with progress | idle
    · obtain ⟨j,later,a,t,hit,member⟩ := progress k
      have absent := noTraffic j later a t hit
      cases c with
      | mk component task =>
        cases component with
        | inl i =>
          cases a with
          | send | receive => contradiction
          | invoke | respond | stop | internal => exact (show False from member)
        | inr e =>
          change ∃ m, PointToPoint.port e a = some (.receive,m) at member
          obtain ⟨m,decoded⟩ := member
          cases a <;> simp_all [PointToPoint.port,channelPort]
    · obtain ⟨j,later,off⟩ := idle k
      exact off ((constant j later).symm ▸ enabled)
  refine ⟨k,after,?_⟩
  intro e
  constructor
  · cases pending : (node (r.stateAt k) (G.source e)).pending e with
    | nil => rfl
    | cons m tail =>
      have enabled := (family_task_enabled_iff (PointToPoint.compatible (endpoints G oldParent registered))
        P (r.stateAt k) (.inl (G.source e)) ⟨e,rfl⟩).mpr
          ⟨.send e m,{node (r.stateAt k) (G.source e) with
            pending := Function.update (node (r.stateAt k) (G.source e)).pending e tail},rfl,rfl,tail,pending,rfl⟩
      exact (disabled _ enabled).elim
  · by_contra queued
    have locally := (LabeledFIFO.deliveryTask_enabled_iff (Act := Act Node Edge) (PointToPoint.port e)
      (.receive e) (fun m => by simp [PointToPoint.port]) (transit (r.stateAt k) e)).mpr queued
    exact disabled ⟨.inr e,()⟩ ((family_task_enabled_iff
      (PointToPoint.compatible (endpoints G oldParent registered)) P (r.stateAt k) (.inr e) ()).mpr locally)

end DistributedAlgorithms.HybridBFS.Registration
