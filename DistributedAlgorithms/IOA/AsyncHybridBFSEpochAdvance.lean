import DistributedAlgorithms.IOA.AsyncHybridBFSEpochBarrier

namespace DistributedAlgorithms.HybridBFS.Epochs

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {width : Nat}
variable {r : Path (Config Node Edge) (Act Node Edge)}

private theorem accept_work_keeps_foreign_flag (i : Node) (e d : Edge) (job : Integrated.Job) (s : Local Edge)
    (here : G.target e = i) (foreign : G.source d ≠ i) :
    (acceptWork G root width i e job s).core.children d = s.core.children d := by
  have different : d ≠ G.reverse e := by
    intro same
    subst d
    exact foreign ((G.source_reverse e).trans here)
  change (Integrated.receiveWork G root (blockAt width s.epoch)
    (fun _ => s.startDepth) (fun _ => s.startParent) i e job s.core).children d = _
  unfold Integrated.receiveWork
  split
  · rfl
  · unfold Integrated.engageOrAck
    have work : (Integrated.perform G (blockAt width s.epoch) (fun _ => s.startDepth)
        (fun _ => s.startParent) i e job s.core).children d = s.core.children d := by
      cases job with
      | search payload => rfl
      | register flag =>
        exact Function.update_of_ne different _ _
      | wake tag =>
        change (if tag = (blockAt width s.epoch).base ∧ s.startParent = some e then
          Integrated.activate G (blockAt width s.epoch) (fun _ => s.startDepth) i s.core
          else s.core).children d = _
        split
        · unfold Integrated.activate
          split <;> rfl
        · rfl
    split <;> exact work

private theorem receive_keeps_foreign_flag (i : Node) (e d : Edge) (p : Packet) (s : Local Edge)
    (here : G.target e = i) (foreign : G.source d ≠ i) :
    (receivePacket G root width i e p s).core.children d = s.core.children d := by
  by_cases inactive : (s.core.stopped || s.finished) = true
  · simp [receivePacket,inactive]
  · obtain ⟨tag,body⟩ := p
    cases body with
    | finish =>
      by_cases allowed : i ≠ root ∧ s.epoch = tag ∧ s.core.search.work.parent = some e ∧ localDrained G i s <;>
        simp [receivePacket,inactive,allowed,finishHere]
    | ack bit =>
      by_cases same : tag = s.epoch <;> simp [receivePacket,inactive,same]
    | work job =>
      by_cases same : tag = s.epoch
      · simpa [receivePacket,inactive,same] using
          accept_work_keeps_foreign_flag (root := root) (width := width) i e d job s here foreign
      · by_cases fresh : s.epoch < tag ∧ i ≠ root ∧ localDrained G i s
        · simpa [receivePacket,inactive,same,fresh,reset] using
            accept_work_keeps_foreign_flag (root := root) (width := width) i e d job (reset tag s) here foreign
        · simp [receivePacket,inactive,same,fresh]

private theorem local_foreign_flag {s t : Local Edge} {a : Act Node Edge} {i : Node}
    (step : localStep G root width i s a t) {d : Edge} (foreign : G.source d ≠ i) :
    t.core.children d = s.core.children d := by
  cases a with
  | invoke _ x => exact x.elim
  | stop => obtain ⟨_,rfl⟩ := step; rfl
  | respond => obtain ⟨_,_,_,_,_,rfl⟩ := step; rfl
  | receive e packet =>
    obtain ⟨here,rfl⟩ := step
    exact receive_keeps_foreign_flag i e d packet s here foreign
  | internal j c =>
    cases c with
    | advance | finish => obtain ⟨_,_,_,_,_,_,_,rfl⟩ := step; rfl
    | close =>
      obtain ⟨_,_,next,inside,rfl⟩ := step
      obtain ⟨_,_,_,_,_,_,rfl⟩ := inside
      rfl
    | block c =>
      obtain ⟨_,_,next,inside,rfl⟩ := step
      cases c with
      | release => obtain ⟨_,_,_,_,_,_,rfl⟩ := inside; rfl
      | begin =>
        obtain ⟨_,_,_,_,rfl⟩ := inside
        unfold Integrated.activate
        split <;> rfl
  | send e p =>
    obtain ⟨_,_,step⟩ := step
    obtain ⟨tag,body⟩ := p
    cases body with
    | finish => obtain ⟨_,_,_,rfl⟩ := step; rfl
    | ack bit =>
      obtain ⟨_,_,next,inside,rfl⟩ := step
      obtain ⟨_,_,_,rfl⟩ := inside
      rfl
    | work job =>
      obtain ⟨_,next,inside,rfl⟩ := step
      cases job <;> obtain ⟨_,_,_,_,_,rfl⟩ := inside <;> rfl

theorem actual_foreign_flag_false (run : r.IsExecution (network G root width))
    (n : Nat) (i : Node) (e : Edge) (foreign : G.source e ≠ i) :
    (node (r.stateAt n) i).core.children e = false := by
  induction n with
  | zero =>
    have init : node (r.stateAt 0) i = initial G root i := run.1 (.inl i)
    simp [init,initial,Integrated.makeInitial]
  | succ n ih =>
    cases hit : r.events.get? n with
    | none => simpa [Path.stateAt,hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      rw [Path.poststate hit]
      have move := run.2 _ _ _ hit
      by_cases here : actor G a = i
      · have step := actor_step move
        rw [here] at step
        exact (local_foreign_flag step foreign).trans ih
      · rwa [other_endpoint move here]

/-- After actual root advance the next phase is physically initialized
under erasure. Other processes do not reset until their own first receipt. -/
theorem actual_advance_starts_next_phase {n : Nat} {t : Config Node Edge}
    (run : r.IsExecution (network G root width))
    (hit : r.events.get? n = some (.internal root .advance,t))
    (closed : ClosedCut G root (r.stateAt n))
    (reciprocal : ∀ e, (node (r.stateAt n) (G.source e)).core.children e = true ↔
      (node (r.stateAt n) (G.target e)).core.search.work.parent = some e)
    (running : ∀ i, (node (r.stateAt n) i).core.stopped = false) :
    let s := r.stateAt n
    let epoch := (node s root).epoch + 1
    let old := fun i => (node s i).core.search.work.distance
    let parents := fun i => (node s i).core.search.work.parent
    InBlock G root epoch old parents t ∧
      (Integrated.network G root (blockAt width epoch) old parents).initial (blockConfig epoch t) := by
  let s := r.stateAt n
  let epoch := (node s root).epoch + 1
  let old := fun i => (node s i).core.search.work.distance
  let parents := fun i => (node s i).core.search.work.parent
  change InBlock G root epoch old parents t ∧
    (Integrated.network G root (blockAt width epoch) old parents).initial (blockConfig epoch t)
  have move := run.2 _ _ _ hit
  have rootMove : localStep G root width root (node s root) (.internal root .advance) (node t root) :=
    actor_step move
  have atRoot : node t root = reset epoch (node s root) := rootMove.2.2.2.2.2.2.2
  have otherNodes (i : Node) (notRoot : i ≠ root) : node t i = node s i :=
    other_endpoint move notRoot.symm
  have resetView (i : Node) : phaseView epoch (node t i) = reset epoch (node s i) := by
    by_cases isRoot : i = root
    · subst i
      rw [atRoot]
      exact phase_view_current rfl
    · rw [otherNodes i isRoot]
      have bounded : (node s i).epoch ≤ (node s root).epoch := epoch_bounded_by_root run n i
      have older : (node s i).epoch < epoch := Nat.lt_succ_of_le bounded
      simp [phaseView,older]
  have empty (e : Edge) : transit t e = [] := by
    have part : Participates (PointToPoint.fifo e : Automaton (List Packet) (Act Node Edge))
        (transit s e) (.internal root .advance) (transit t e) := move.2 (.inr e)
    have kept : transit t e = transit s e := by
      simpa [Participates,PointToPoint.port,LabeledFIFO.channel] using part
    exact kept.trans (closed.empty e)
  constructor
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [atRoot]; rfl
    · intro i
      by_cases isRoot : i = root
      · subst i; rw [atRoot]; exact running root
      · rw [otherNodes i isRoot]; exact running i
    · intro i
      by_cases isRoot : i = root
      · subst i; rw [atRoot]; rfl
      · rw [otherNodes i isRoot]; exact closed.unfinished i
    · intro i
      by_cases isRoot : i = root
      · subst i; rw [atRoot]; exact le_rfl
      · rw [otherNodes i isRoot]
        exact (epoch_bounded_by_root run n i).trans (Nat.le_succ _)
    · intro i older
      by_cases isRoot : i = root
      · subst i; rw [atRoot] at older; exact (Nat.lt_irrefl _ older).elim
      · rw [otherNodes i isRoot]; exact closed.drained i
    · intro i; rw [resetView]; rfl
    · intro i; rw [resetView]; rfl
    · intro e p member; rw [empty] at member; exact (List.not_mem_nil member).elim
  · have initialFlags (i : Node) (e : Edge) :
        (node s i).core.children e = decide (G.source e = i ∧ parents (G.target e) = some e) := by
      by_cases owner : G.source e = i
      · subst i
        simp only [true_and]
        exact Bool.eq_iff_iff.mpr (by simpa [parents] using reciprocal e)
      · simpa only [owner, false_and, decide_false] using actual_foreign_flag_false run n i e owner
    have initialFlagsFun (i : Node) :
        (node s i).core.children = fun e => decide (G.source e = i ∧ parents (G.target e) = some e) :=
      funext (initialFlags i)
    intro component
    cases component with
    | inr e =>
      change (transit t e).filterMap _ = []
      rw [empty]; rfl
    | inl i =>
      change (phaseView epoch (node t i)).core = Integrated.makeInitial G old parents i
      rw [resetView]
      simp [reset,Integrated.makeInitial,old,parents,initialFlagsFun]
      exact running i


end DistributedAlgorithms.HybridBFS.Epochs

