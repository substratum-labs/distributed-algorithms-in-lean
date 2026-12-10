import DistributedAlgorithms.IOA.AsyncHybridBFSEpochTerminalSend

namespace DistributedAlgorithms.HybridBFS.Epochs

open IOA
open AsyncSpanningTree (Wiring)
open AsyncBellmanFord (HopWalk)
open LayeredBFS (frontier)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge] [Countable Node] [Countable Edge]
variable {G : Wiring Node Edge} {root : Node} {width : Nat}
variable {r : Path (Config Node Edge) (Act Node Edge)}

omit [Countable Node] [Countable Edge] in
theorem root_finished_after_finish (run : r.IsExecution (network G root width))
    {n : Nat} {t : Config Node Edge} (finish : r.events.get? n = some (.internal root .finish,t)) :
    (node (r.stateAt (n+1)) root).finished = true := by
  have localMove : localStep G root width root (node (r.stateAt n) root)
      (.internal root .finish) (node t root) := actor_step (run.2 _ _ _ finish)
  have post : node t root = finishHere (node (r.stateAt n) root) := localMove.2.2.2.2.2.2.2
  rw [Path.poststate finish,post]
  rfl

omit [Countable Node] [Countable Edge] in
private theorem terminal_packet_finishes_target (run : r.IsExecution (network G root width))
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

/-- Terminal dissemination uses exactly the actual FIFO send and receive
steps along a shortest-parent tree. Every labeled process eventually
latches finish. -/
theorem every_labeled_vertex_finishes (fair : r.IsFairExecution (tasks G root width))
    (noStops : NoStops r) {n : Nat} (completion : finishedAt r G root n)
    {i : Node} {d : Nat} (labeled : (node (r.stateAt n) i).core.search.work.distance = some d) :
    ∃ k > n, (node (r.stateAt k) i).finished = true := by
  obtain ⟨⟨t,finish⟩,snapshot,cut,running,epochs⟩ := completion
  induction d generalizing i with
  | zero =>
    have walk := ((snapshot.1 i 0).mp labeled).1
    cases walk
    exact ⟨n+1,Nat.lt_succ_self n,root_finished_after_finish fair.1 finish⟩
  | succ d ih =>
    obtain ⟨e,chosen,target,sourceDepth⟩ := snapshot.2.1 i d labeled
    have parentDone := ih sourceDepth
    obtain ⟨k,after,done⟩ := parentDone
    have flag := (snapshot.2.2 e).mpr (target.symm ▸ chosen)
    obtain ⟨j,later,sentState,sent⟩ := finished_source_eventually_sends fair noStops finish cut running e flag after done
    obtain ⟨receipt,afterSend,receivedState,received,_⟩ := PointToPoint.network_send_eventually_received
      (endpoints G root width) (processTasks G root width) r e fair sent
    have nonroot : i ≠ root := by
      intro same
      have labelRoot : (node (r.stateAt n) root).core.search.work.distance = some (d+1) := same ▸ labeled
      have layer := (snapshot.1 root (d+1)).mp labelRoot
      exact layer.2 0 (Nat.zero_lt_succ d) HopWalk.zero
    have tagMatches : (node (r.stateAt n) (G.target e)).epoch = (node (r.stateAt n) (G.source e)).epoch :=
      (epochs (G.target e) (d+1) (target.symm ▸ labeled)).trans
        (epochs (G.source e) d sourceDepth).symm
    have closed := terminal_packet_finishes_target fair.1 noStops finish cut running
      (target.symm ▸ nonroot) (target.symm ▸ chosen) tagMatches (later.trans afterSend) received
    exact ⟨receipt+1,(later.trans afterSend).trans (Nat.lt_succ_self receipt),target ▸ closed⟩


end DistributedAlgorithms.HybridBFS.Epochs

