import DistributedAlgorithms.IOA.AsyncHybridBFSEpochTerminalOutput
import DistributedAlgorithms.IOA.AsyncHybridBFSEpochClockGap

namespace DistributedAlgorithms.HybridBFS.Epochs

open IOA
open AsyncSpanningTree (Wiring)
open AsyncBellmanFord (HopWalk)
open LayeredBFS (frontier)
open scoped NNReal

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge] [Countable Node] [Countable Edge]
variable {G : Wiring Node Edge} {root : Node} {width : Nat}
variable {r : Path (Config Node Edge) (Act Node Edge)}
variable {bound : (tasks G root width).Task → Option Duration} {time : Nat → ℝ≥0}

/-- Per-packet wire delivery cap: every physically sent packet on directed edge
`e` is delivered strictly later within at most `wireD` elapsed time. -/
def WireDeliveryCap (r : Path (Config Node Edge) (Act Node Edge))
    (time : Nat → ℝ≥0) (wireD : ℝ≥0) : Prop :=
  ∀ e i p s, r.events.get? i = some (.send e p,s) →
    ∃ j > i, ∃ t, r.events.get? j = some (.receive e p,t) ∧
      time (j+1) ≤ time (i+1) + wireD

private def terminalSentBetween (r : Path (Config Node Edge) (Act Node Edge))
    (e : Edge) (first last : Nat) : Prop :=
  ∃ j, first < j ∧ j < last ∧
    ∃ tag s, r.events.get? j = some (.send e ⟨tag,.finish⟩,s)

omit [Countable Node] [Countable Edge] in
private theorem finish_pending_or_sent_at (run : r.IsExecution (network G root width)) (noStops : NoStops r)
    {n : Nat} {t : Config Node Edge} (finish : r.events.get? n = some (.internal root .finish,t))
    (cut : ClosedCut G root (r.stateAt n)) (e : Edge)
    (registered : (node (r.stateAt n) (G.source e)).core.children e = true)
    (k : Nat) (after : n+1 ≤ k) :
    (node (r.stateAt k) (G.source e)).finished = true →
      (node (r.stateAt k) (G.source e)).finishPending e = true ∨ terminalSentBetween r e n k := by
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
    have keepWitness : terminalSentBetween r e n j → terminalSentBetween r e n (j+1) := by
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

omit [Countable Node] [Countable Edge] in
private theorem terminal_packet_finishes_node (run : r.IsExecution (network G root width))
    (noStops : NoStops r) {n j : Nat} {t u : Config Node Edge}
    (finish : r.events.get? n = some (.internal root .finish,t))
    (cut : ClosedCut G root (r.stateAt n))
    (running : ∀ i, (node (r.stateAt n) i).core.stopped = false)
    {e : Edge} (nonroot : G.target e ≠ root)
    (parent : (node (r.stateAt n) (G.target e)).core.search.work.parent = some e)
    (epochAt : (node (r.stateAt n) (G.target e)).epoch = (node (r.stateAt n) (G.source e)).epoch)
    (after : n < j)
    (hit : r.events.get? j = some (.receive e ⟨(node (r.stateAt n) (G.source e)).epoch,.finish⟩,u)) :
    (node (r.stateAt (j+1)) (G.target e)).finished = true := by
  have terminal := terminal_from_root_finish run noStops finish cut j after
  let i := G.target e
  let s := node (r.stateAt j) i
  have physical : localStep G root width i s
      (.receive e ⟨(node (r.stateAt n) (G.source e)).epoch,.finish⟩) (node u i) :=
    actor_step (run.2 _ _ _ hit)
  have post := physical.2
  have active : s.core.stopped = false := by
    change (node (r.stateAt j) i).core.stopped = false
    rw [terminal.core]
    exact running i
  have parentStill : s.core.search.work.parent = some e := by
    change (node (r.stateAt j) i).core.search.work.parent = some e
    rwa [terminal.core]
  have same : s.epoch = (node (r.stateAt n) (G.source e)).epoch :=
    (terminal.epoch i).trans epochAt
  have idle : localDrained G i s := terminal.drained i
  rw [Path.poststate hit]
  change (node u i).finished = true
  rw [post]
  cases done : s.finished <;> simp [receivePacket,active,done,nonroot,same,parentStill,idle,finishHere,i]

/-- Once `G.source e` has latched `finished = true` at index `k > n`, its
registered outgoing port `e` sends the terminal `finish` packet within at most
`ell` elapsed time under an admissible clock. -/
theorem terminal_finish_send_deadline (run : r.IsExecution (network G root width))
    (noStops : NoStops r) (clock : r.Admissible (tasks G root width) bound time)
    {ell : ℝ≥0}
    {n : Nat} {t : Config Node Edge}
    (finish : r.events.get? n = some (.internal root .finish,t))
    (cut : ClosedCut G root (r.stateAt n))
    (running : ∀ i, (node (r.stateAt n) i).core.stopped = false)
    (e : Edge) (registered : (node (r.stateAt n) (G.source e)).core.children e = true)
    (sendCap : ∃ b, bound ⟨.inl (G.source e),.inr (.inr (.inl ⟨e,rfl⟩))⟩ = some b ∧ b.val ≤ ell)
    {k : Nat} (after : n < k) (finished : (node (r.stateAt k) (G.source e)).finished = true) :
    ∃ j > n, ∃ u,
      r.events.get? j = some (.send e ⟨(node (r.stateAt n) (G.source e)).epoch,.finish⟩,u) ∧
      time (j+1) ≤ time k + ell := by
  have tagMatch (j : Nat) (later : n < j) {tag : Nat} {u : Config Node Edge}
      (hit : r.events.get? j = some (.send e ⟨tag,.finish⟩,u)) :
      r.events.get? j = some (.send e ⟨(node (r.stateAt n) (G.source e)).epoch,.finish⟩,u) := by
    have step := actor_step (run.2 _ _ _ hit)
    have atEpoch : tag = (node (r.stateAt j) (G.source e)).epoch := step.2.1
    rw [(terminal_from_root_finish run noStops finish cut j later).epoch] at atEpoch
    simpa only [atEpoch] using hit
  rcases finish_pending_or_sent_at run noStops finish cut e registered k after finished with
    pending | ⟨j,afterN,beforeK,tag,u,hit⟩
  · let i := G.source e
    let port : Outgoing G i := ⟨e,rfl⟩
    let localTask : Task G i := .inr (.inr (.inl port))
    let c : (tasks G root width).Task := ⟨.inl i,localTask⟩
    let family := PointToPoint.localTasks (endpoints G root width) (processTasks G root width)
    have mkEnabled (m : Nat) (later : k ≤ m)
        (pend : (node (r.stateAt m) i).finishPending e = true) :
        (tasks G root width).Enabled c (r.stateAt m) := by
      have active : (node (r.stateAt m) i).core.stopped = false := by
        rw [(terminal_from_root_finish run noStops finish cut m (after.trans_le later)).core]
        exact running i
      have stillDone := finished_persists run later finished
      let post : Local Edge :=
        {node (r.stateAt m) i with finishPending := Function.update (node (r.stateAt m) i).finishPending e false}
      have move : localStep G root width i (node (r.stateAt m) i)
          (.send e ⟨(node (r.stateAt m) i).epoch,.finish⟩) post :=
        ⟨rfl,rfl,active,stillDone,pend,rfl⟩
      have member : (processTasks G root width i).member localTask
          (.send e ⟨(node (r.stateAt m) i).epoch,.finish⟩) := by
        simp [processTasks,taskOf,localTask,port,i]
      exact (family_task_enabled_iff (PointToPoint.compatible (endpoints G root width)) family
        (r.stateAt m) (.inl i) localTask).mpr
        ⟨.send e ⟨(node (r.stateAt m) i).epoch,.finish⟩,post,member,move⟩
    obtain ⟨b,hasB,bLe⟩ := sendCap
    obtain ⟨j,kLeJ,⟨a,u,hit,member | disabled⟩,byTime⟩ := clock.wait c k b hasB (mkEnabled k le_rfl pending)
    · have boundTime : time (j+1) ≤ time k + ell := byTime.trans (add_le_add le_rfl bLe)
      change taskOf G i a = some localTask at member
      cases a with
      | invoke _ x => exact x.elim
      | stop | receive => contradiction
      | respond j' _ => by_cases here : j' = i <;> simp [taskOf,here,localTask] at member
      | internal j' _ => by_cases here : j' = i <;> simp [taskOf,here,localTask] at member
      | send p msg =>
        obtain ⟨tag,body⟩ := msg
        cases body with
        | work _ | ack _ => by_cases here : G.source p = i <;> simp [taskOf,here,localTask] at member
        | finish =>
          by_cases here : G.source p = i
          · simp [taskOf,here,localTask,port] at member
            subst member
            exact ⟨j,after.trans_le kLeJ,u,tagMatch j (after.trans_le kLeJ) hit,boundTime⟩
          · simp [taskOf,here,localTask] at member
    · have boundTime : time (j+1) ≤ time k + ell := byTime.trans (add_le_add le_rfl bLe)
      rw [← Path.poststate hit] at disabled
      have afterJ1 : n+1 ≤ j+1 := Nat.succ_le_succ (after.le.trans kLeJ)
      have doneJ1 := finished_persists run (kLeJ.trans (Nat.le_succ j)) finished
      rcases finish_pending_or_sent_at run noStops finish cut e registered (j+1) afterJ1 doneJ1 with
        stillPend | ⟨j',afterN,ltJ1,tag,u',hit'⟩
      · exact (disabled (mkEnabled (j+1) (kLeJ.trans (Nat.le_succ j)) stillPend)).elim
      · exact ⟨j',afterN,u',tagMatch j' afterN hit',
          (clock.mono (Nat.succ_le_of_lt ltJ1)).trans boundTime⟩
  · exact ⟨j,afterN,u,tagMatch j afterN hit,
      (clock.mono (Nat.succ_le_of_lt beforeK)).trans (le_add_of_nonneg_right zero_le)⟩

/-- Parallel terminal wave: every vertex labeled at shortest-path distance `d`
latches `finished = true` within `d * (ell + wireD)` elapsed time after root's
`.internal root .finish` step. -/
theorem terminal_every_labeled_finishes_by (run : r.IsExecution (network G root width))
    (noStops : NoStops r) (clock : r.Admissible (tasks G root width) bound time)
    {ell wireD : ℝ≥0}
    (wire : WireDeliveryCap r time wireD)
    (sendCap : ∀ e, ∃ b, bound ⟨.inl (G.source e),.inr (.inr (.inl ⟨e,rfl⟩))⟩ = some b ∧ b.val ≤ ell)
    {n : Nat} (completion : finishedAt r G root n)
    {i : Node} {d : Nat} (labeled : (node (r.stateAt n) i).core.search.work.distance = some d) :
    ∃ k > n, (node (r.stateAt k) i).finished = true ∧
      time k ≤ time (n+1) + (d : ℝ≥0) * (ell + wireD) := by
  obtain ⟨⟨t,finish⟩,snapshot,cut,running,epochs⟩ := completion
  induction d generalizing i with
  | zero =>
    have walk := ((snapshot.1 i 0).mp labeled).1
    cases walk
    refine ⟨n+1,Nat.lt_succ_self n,root_finished_after_finish run finish,?_⟩
    simp
  | succ d ih =>
    obtain ⟨e,chosen,target,sourceDepth⟩ := snapshot.2.1 i d labeled
    obtain ⟨k,after,done,timeK⟩ := ih sourceDepth
    have flag := (snapshot.2.2 e).mpr (target.symm ▸ chosen)
    obtain ⟨j,afterSend,u,sent,timeJ⟩ :=
      terminal_finish_send_deadline run noStops clock finish cut running e flag (sendCap e) after done
    obtain ⟨receipt,afterRec,v,received,timeRec⟩ := wire e j _ u sent
    have nonroot : i ≠ root := by
      intro same
      have labelRoot : (node (r.stateAt n) root).core.search.work.distance = some (d+1) := same ▸ labeled
      have layer := (snapshot.1 root (d+1)).mp labelRoot
      exact layer.2 0 (Nat.zero_lt_succ d) HopWalk.zero
    have tagMatches : (node (r.stateAt n) (G.target e)).epoch = (node (r.stateAt n) (G.source e)).epoch :=
      (epochs (G.target e) (d+1) (target.symm ▸ labeled)).trans
        (epochs (G.source e) d sourceDepth).symm
    have closed := terminal_packet_finishes_node run noStops finish cut running
      (target.symm ▸ nonroot) (target.symm ▸ chosen) tagMatches (afterSend.trans afterRec) received
    refine ⟨receipt+1,(afterSend.trans afterRec).trans (Nat.lt_succ_self receipt),target ▸ closed,?_⟩
    calc
      time (receipt+1) ≤ time (j+1) + wireD := timeRec
      _ ≤ (time k + ell) + wireD := add_le_add timeJ le_rfl
      _ = time k + (ell + wireD) := add_assoc _ _ _
      _ ≤ (time (n+1) + (d : ℝ≥0) * (ell + wireD)) + (ell + wireD) := add_le_add timeK le_rfl
      _ = time (n+1) + ((d+1 : Nat) : ℝ≥0) * (ell + wireD) := by
        rw [Nat.cast_succ,add_mul,one_mul,add_assoc]

/-- Once `i` has latched `finished = true` at index `k > n`, it emits its exact
distance output `.respond i d` within at most `ell` additional elapsed time. -/
theorem terminal_labeled_outputs_by (run : r.IsExecution (network G root width))
    (noStops : NoStops r) (clock : r.Admissible (tasks G root width) bound time)
    {ell wireD : ℝ≥0}
    (wire : WireDeliveryCap r time wireD)
    (sendCap : ∀ e : Edge, ∃ b, bound ⟨.inl (G.source e),.inr (.inr (.inl ⟨e,rfl⟩))⟩ = some b ∧ b.val ≤ ell)
    (respCap : ∀ i : Node, ∃ b, bound ⟨.inl i,.inr (.inr (.inr (.inr ())))⟩ = some b ∧ b.val ≤ ell)
    {n : Nat} (completed : finishedAt r G root n) {i : Node} {d : Nat}
    (known : (node (r.stateAt n) i).core.search.work.distance = some d) :
    ∃ j > n, ∃ t, r.events.get? j = some (.respond i d,t) ∧
      time (j+1) ≤ time (n+1) + (d : ℝ≥0) * (ell + wireD) + ell := by
  obtain ⟨k,after,done,timeK⟩ :=
    terminal_every_labeled_finishes_by run noStops clock wire sendCap completed known
  obtain ⟨⟨u0,finish⟩,snapshot,cut,running,epochs⟩ := completed
  have correct (m : Nat) (afterFinish : n < m) {value : Nat} {post : Config Node Edge}
      (hit : r.events.get? m = some (.respond i value,post)) : value = d := by
    have output := (actual_output_after_root_finish run hit).1
    rw [(terminal_from_root_finish run noStops finish cut m afterFinish).core,known] at output
    exact (Option.some.inj output).symm
  cases ret : (node (r.stateAt k) i).returned with
  | true =>
    obtain ⟨j,before,value,s,hit⟩ := returned_has_output run k i ret
    have afterN : n < j := Nat.lt_of_not_ge (fun prior => no_output_before_finish_boundary run cut prior hit)
    have same := correct j afterN hit
    exact ⟨j,afterN,s,by simpa only [same] using hit,
      ((clock.mono (Nat.succ_le_of_lt before)).trans timeK).trans (le_add_of_nonneg_right zero_le)⟩
  | false =>
    let c : (tasks G root width).Task := ⟨.inl i,.inr (.inr (.inr (.inr ())))⟩
    let family := PointToPoint.localTasks (endpoints G root width) (processTasks G root width)
    have mkEnabled (m : Nat) (later : k ≤ m) (fresh : (node (r.stateAt m) i).returned = false) :
        (tasks G root width).Enabled c (r.stateAt m) := by
      have terminal := terminal_from_root_finish run noStops finish cut m (after.trans_le later)
      have active : (node (r.stateAt m) i).core.stopped = false := by rw [terminal.core]; exact running i
      have atDepth : (node (r.stateAt m) i).core.search.work.distance = some d := by rwa [terminal.core]
      have stillDone := finished_persists run later done
      let post : Local Edge := {node (r.stateAt m) i with returned := true}
      have move : localStep G root width i (node (r.stateAt m) i) (.respond i d) post :=
        ⟨rfl,active,stillDone,fresh,atDepth,rfl⟩
      have member : (processTasks G root width i).member (.inr (.inr (.inr (.inr ())))) (.respond i d) := by
        simp [processTasks,taskOf]
      exact (family_task_enabled_iff (PointToPoint.compatible (endpoints G root width)) family
        (r.stateAt m) (.inl i) (.inr (.inr (.inr (.inr ()))))).mpr ⟨.respond i d,post,member,move⟩
    obtain ⟨b,hasB,bLe⟩ := respCap i
    obtain ⟨j,kLeJ,⟨a,u,hit,member | disabled⟩,byTime⟩ := clock.wait c k b hasB (mkEnabled k le_rfl ret)
    · have boundTime : time (j+1) ≤ time (n+1) + (d : ℝ≥0) * (ell + wireD) + ell :=
        byTime.trans (add_le_add timeK bLe)
      change taskOf G i a = some (.inr (.inr (.inr (.inr ())))) at member
      cases a with
      | invoke _ x => exact x.elim
      | stop | receive => contradiction
      | internal j' _ => by_cases here : j' = i <;> simp [taskOf,here] at member
      | send e p =>
        obtain ⟨tag,body⟩ := p
        cases body <;> by_cases here : G.source e = i <;> simp [taskOf,here] at member
      | respond j' value =>
        by_cases here : j' = i
        · subst j'
          have same := correct j (after.trans_le kLeJ) hit
          exact ⟨j,after.trans_le kLeJ,u,by simpa only [same] using hit,boundTime⟩
        · simp [taskOf,here] at member
    · have boundTime : time (j+1) ≤ time (n+1) + (d : ℝ≥0) * (ell + wireD) + ell :=
        byTime.trans (add_le_add timeK bLe)
      rw [← Path.poststate hit] at disabled
      cases retJ1 : (node (r.stateAt (j+1)) i).returned with
      | false => exact (disabled (mkEnabled (j+1) (kLeJ.trans (Nat.le_succ j)) retJ1)).elim
      | true =>
        obtain ⟨j',before,value,s,hit'⟩ := returned_has_output run (j+1) i retJ1
        have afterN : n < j' := Nat.lt_of_not_ge (fun prior => no_output_before_finish_boundary run cut prior hit')
        have same := correct j' afterN hit'
        exact ⟨j',afterN,s,by simpa only [same] using hit',
          (clock.mono (Nat.succ_le_of_lt before)).trans boundTime⟩

/-- End-to-end parallel terminal dissemination bound: once root finishes at `n`,
every reachable vertex within hop depth `H` outputs its exact shortest-path
distance within `H * (ell + wireD) + ell` elapsed time. -/
theorem terminal_all_reachable_output_within_parallel_bound
    (run : r.IsExecution (network G root width))
    (noStops : NoStops r) (clock : r.Admissible (tasks G root width) bound time)
    {ell wireD : ℝ≥0}
    (wire : WireDeliveryCap r time wireD)
    (sendCap : ∀ e : Edge, ∃ b, bound ⟨.inl (G.source e),.inr (.inr (.inl ⟨e,rfl⟩))⟩ = some b ∧ b.val ≤ ell)
    (respCap : ∀ i : Node, ∃ b, bound ⟨.inl i,.inr (.inr (.inr (.inr ())))⟩ = some b ∧ b.val ≤ ell)
    {n H : Nat} (completed : finishedAt r G root n)
    (reachableWithin : ∀ i d, i ∈ frontier G root d → d ≤ H) :
    ∀ i d, i ∈ frontier G root d →
      ∃ j > n, ∃ t, r.events.get? j = some (.respond i d,t) ∧
        time (j+1) ≤ time (n+1) + (H : ℝ≥0) * (ell + wireD) + ell := by
  intro i d mem
  have known : (node (r.stateAt n) i).core.search.work.distance = some d :=
    (completed.2.1.1 i d).mpr mem
  obtain ⟨j,after,t,hit,boundTime⟩ :=
    terminal_labeled_outputs_by run noStops clock wire sendCap respCap completed known
  have dLeH : (d : ℝ≥0) ≤ (H : ℝ≥0) := Nat.cast_le.mpr (reachableWithin i d mem)
  refine ⟨j,after,t,hit,boundTime.trans ?_⟩
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right dLeH zero_le)) le_rfl


end DistributedAlgorithms.HybridBFS.Epochs

