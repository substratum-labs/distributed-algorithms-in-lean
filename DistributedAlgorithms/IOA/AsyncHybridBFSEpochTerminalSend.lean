import DistributedAlgorithms.IOA.AsyncHybridBFSEpochTerminalInvariant

namespace DistributedAlgorithms.HybridBFS.Epochs

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {width : Nat}
variable {r : Path (Config Node Edge) (Act Node Edge)}

private def terminalSent (r : Path (Config Node Edge) (Act Node Edge))
    (e : Edge) (first last : Nat) : Prop :=
  ∃ j, first < j ∧ j < last ∧
    ∃ tag s, r.events.get? j = some (.send e ⟨tag,.finish⟩,s)

private theorem finish_pending_or_sent (run : r.IsExecution (network G root width)) (noStops : NoStops r)
    {n : Nat} {t : Config Node Edge} (finish : r.events.get? n = some (.internal root .finish,t))
    (cut : ClosedCut G root (r.stateAt n)) (e : Edge)
    (registered : (node (r.stateAt n) (G.source e)).core.children e = true)
    (k : Nat) (after : n+1 ≤ k) :
    (node (r.stateAt k) (G.source e)).finished = true →
      (node (r.stateAt k) (G.source e)).finishPending e = true ∨ terminalSent r e n k := by
  induction k, after using Nat.le_induction with
  | base =>
    intro finished
    rw [Path.poststate finish] at finished ⊢
    have step := run.2 _ _ _ finish
    by_cases here : root = G.source e
    · have localMove : localStep G root width root (node (r.stateAt n) root)
          (.internal root .finish) (node t root) := actor_step step
      have post : node t root = finishHere (node (r.stateAt n) root) := localMove.2.2.2.2.2.2.2
      rw [← here,post]
      exact Or.inl (here ▸ registered)
    · change actor G (.internal root .finish : Act Node Edge) ≠ G.source e at here
      rw [other_endpoint step here,cut.unfinished] at finished
      contradiction
  | succ j later ih =>
    intro finished
    have keepWitness : terminalSent r e n j → terminalSent r e n (j+1) := by
      rintro ⟨k,after,before,rest⟩
      exact ⟨k,after,before.trans (Nat.lt_succ_self j),rest⟩
    cases hit : r.events.get? j with
    | none =>
      have same : r.stateAt (j+1) = r.stateAt j := by simp [Path.stateAt,hit]
      rw [same] at finished ⊢
      exact (ih finished).imp_right keepWitness
    | some event =>
      obtain ⟨a,s⟩ := event
      rw [Path.poststate hit] at finished ⊢
      have step := run.2 _ _ _ hit
      have terminal := terminal_from_root_finish run noStops finish cut j later
      have kind := terminal_step_kind terminal step (fun i same => noStops j i s (same ▸ hit))
      by_cases here : actor G a = G.source e
      · cases kind with
        | send port tag post =>
          change G.source port = G.source e at here
          rw [here] at post
          by_cases same : port = e
          · subst port
            exact Or.inr ⟨j,later,Nat.lt_succ_self j,tag,s,hit⟩
          · rw [post] at finished ⊢
            rcases ih finished with pending | sent
            · exact Or.inl (by
                change Function.update (node (r.stateAt j) (G.source e)).finishPending port false e = true
                rwa [Function.update_of_ne (Ne.symm same)])
            · exact Or.inr (keepWitness sent)
        | receive port tag post =>
          change G.target port = G.source e at here
          rw [here] at post
          rcases post with stays | started
          · rw [stays] at finished ⊢
            exact (ih finished).imp_right keepWitness
          · rw [started]
            exact Or.inl (by
              change (node (r.stateAt j) (G.source e)).core.children e = true
              rwa [terminal.core])
        | respond i d known fresh post =>
          change i = G.source e at here
          rw [here] at post
          rw [post] at finished ⊢
          exact (ih finished).imp_right keepWitness
      · rw [other_endpoint step here] at finished ⊢
        exact (ih finished).imp_right keepWitness

variable [Countable Node] [Countable Edge]

/-- An actual finished process eventually sends a terminal notification
on each of its registered outgoing ports. -/
theorem finished_source_eventually_sends (fair : r.IsFairExecution (tasks G root width))
    (noStops : NoStops r) {n : Nat} {t : Config Node Edge}
    (finish : r.events.get? n = some (.internal root .finish,t))
    (cut : ClosedCut G root (r.stateAt n))
    (running : ∀ i, (node (r.stateAt n) i).core.stopped = false)
    (e : Edge) (registered : (node (r.stateAt n) (G.source e)).core.children e = true)
    {k : Nat} (after : n < k) (finished : (node (r.stateAt k) (G.source e)).finished = true) :
    ∃ j > n, ∃ u, r.events.get? j = some (.send e ⟨(node (r.stateAt n) (G.source e)).epoch,.finish⟩,u) := by
  classical
  have doSend (j : Nat) (later : n < j) {tag : Nat} {u : Config Node Edge}
      (hit : r.events.get? j = some (.send e ⟨tag,.finish⟩,u)) :
      ∃ m > n, ∃ v, r.events.get? m =
        some (.send e ⟨(node (r.stateAt n) (G.source e)).epoch,.finish⟩,v) := by
    have step := actor_step (fair.1.2 _ _ _ hit)
    have atEpoch : tag = (node (r.stateAt j) (G.source e)).epoch := step.2.1
    rw [(terminal_from_root_finish fair.1 noStops finish cut j later).epoch] at atEpoch
    exact ⟨j,later,u,by simpa only [atEpoch] using hit⟩
  by_contra missing
  let i := G.source e
  let port : Outgoing G i := ⟨e,rfl⟩
  let localTask : Task G i := .inr (.inr (.inl port))
  let c : (tasks G root width).Task := ⟨.inl i,localTask⟩
  let family := PointToPoint.localTasks (endpoints G root width) (processTasks G root width)
  have enabled (m : Nat) (later : k ≤ m) : (tasks G root width).Enabled c (r.stateAt m) := by
    have afterFirst := after.trans_le later
    have currentlyDone := finished_persists fair.1 later finished
    have pending : (node (r.stateAt m) i).finishPending e = true := by
      rcases finish_pending_or_sent fair.1 noStops finish cut e registered m afterFirst currentlyDone with
        inQueue | sent
      · exact inQueue
      · obtain ⟨j,after,_,tag,u,hit⟩ := sent
        exact (missing (doSend j after hit)).elim
    have active : (node (r.stateAt m) i).core.stopped = false := by
      rw [(terminal_from_root_finish fair.1 noStops finish cut m afterFirst).core]
      exact running i
    let p : Packet := ⟨(node (r.stateAt m) i).epoch,.finish⟩
    let post : Local Edge := {node (r.stateAt m) i with
      finishPending := Function.update (node (r.stateAt m) i).finishPending e false}
    have member : (processTasks G root width i).member localTask (.send e p) := by
      simp [processTasks,taskOf,p,localTask,port,i]
    have move : localStep G root width i (node (r.stateAt m) i) (.send e p) post :=
      ⟨rfl,rfl,active,currentlyDone,pending,rfl⟩
    exact (family_task_enabled_iff (PointToPoint.compatible (endpoints G root width)) family
      (r.stateAt m) (.inl i) localTask).mpr ⟨.send e p,post,member,move⟩
  rcases fair.2 c with occurs | off
  · obtain ⟨m,later,a,u,hit,member⟩ := occurs k
    change taskOf G i a = some localTask at member
    cases a with
    | invoke _ x => exact x.elim
    | stop | receive => contradiction
    | respond j d | internal j d =>
      by_cases here : j = i <;> simp [taskOf,here,localTask] at member
    | send d p =>
      obtain ⟨tag,body⟩ := p
      by_cases localPort : G.source d = i
      · cases body with
        | ack | work => simp [taskOf,localPort,localTask] at member
        | finish =>
          simp only [taskOf,localPort,dite_eq_left,localTask,Option.some.injEq,Sum.inr.injEq,Sum.inl.injEq] at member
          have same : d = e := congrArg Subtype.val member
          subst d
          exact missing (doSend m (after.trans_le later) hit)
      · simp [taskOf,localPort] at member
  · obtain ⟨m,later,disabled⟩ := off k
    exact disabled (enabled m later)


end DistributedAlgorithms.HybridBFS.Epochs

