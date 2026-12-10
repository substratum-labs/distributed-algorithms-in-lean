import DistributedAlgorithms.IOA.AsyncHybridBFSEpochTermination

namespace DistributedAlgorithms.HybridBFS.Epochs

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {width : Nat}
variable {r : Path (Config Node Edge) (Act Node Edge)}

/-- After root finish, the computational state and epoch of every
process is fixed. Only the terminal broadcast and output remain. -/
structure Terminal (G : Wiring Node Edge) (root : Node) (frozen s : Config Node Edge) : Prop where
  rootDone : (node s root).finished = true
  core : ∀ i, (node s i).core = (node frozen i).core
  epoch : ∀ i, (node s i).epoch = (node frozen i).epoch
  drained : ∀ i, localDrained G i (node s i)
  packets : ∀ e p, p ∈ transit s e → p.payload = .finish

inductive TerminalStep (G : Wiring Node Edge) (s t : Config Node Edge) : Act Node Edge → Prop
  | send (e : Edge) (tag : Nat)
      (post : node t (G.source e) =
        {node s (G.source e) with finishPending := Function.update (node s (G.source e)).finishPending e false}) :
      TerminalStep G s t (.send e ⟨tag,.finish⟩)
  | receive (e : Edge) (tag : Nat)
      (post : node t (G.target e) = node s (G.target e) ∨
        node t (G.target e) = finishHere (node s (G.target e))) :
      TerminalStep G s t (.receive e ⟨tag,.finish⟩)
  | respond (i : Node) (d : Nat)
      (known : (node s i).core.search.work.distance = some d)
      (fresh : (node s i).returned = false)
      (post : node t i = {node s i with returned := true}) :
      TerminalStep G s t (.respond i d)

private theorem terminal_receipt {s : Local Edge} {i : Node} {e : Edge} {tag : Nat} :
    receivePacket G root width i e ⟨tag,.finish⟩ s = s ∨
      receivePacket G root width i e ⟨tag,.finish⟩ s = finishHere s := by
  by_cases inactive : (s.core.stopped || s.finished) = true
  · exact Or.inl (by simp [receivePacket,inactive])
  · by_cases allowed : i ≠ root ∧ s.epoch = tag ∧ s.core.search.work.parent = some e ∧ localDrained G i s
    · exact Or.inr (by simp [receivePacket,inactive,allowed])
    · exact Or.inl (by simp [receivePacket,inactive,allowed])

/-- Exhaust the possible actual events after the root enters finish. -/
theorem terminal_step_kind {frozen s t : Config Node Edge} {a : Act Node Edge}
    (terminal : Terminal G root frozen s) (step : (network G root width).step s a t)
    (live : ∀ j, a ≠ .stop j) : TerminalStep G s t a := by
  have physical := actor_step step
  cases a with
  | invoke _ x => exact x.elim
  | stop j => exact (live j rfl).elim
  | respond i d =>
    exact .respond i d physical.2.2.2.2.1 physical.2.2.2.1 physical.2.2.2.2.2
  | receive e p =>
    have part : Participates (PointToPoint.fifo e : Automaton (List Packet) (Act Node Edge))
        (transit s e) (.receive e p) (transit t e) := step.2 (.inr e)
    have head : transit s e = p :: transit t e := by
      simpa [Participates,PointToPoint.port,LabeledFIFO.channel,SerialFIFO.single,SerialFIFO.channel] using part
    have body := terminal.packets e p (head ▸ List.mem_cons_self)
    obtain ⟨tag,payload⟩ := p
    change payload = .finish at body
    subst payload
    have effect : node t (G.target e) = receivePacket G root width (G.target e) e ⟨tag,.finish⟩
        (node s (G.target e)) := physical.2
    exact .receive e tag (by rw [effect]; exact terminal_receipt)
  | internal i c =>
    change localStep G root width i (node s i) (.internal i c) (node t i) at physical
    cases c with
    | advance | finish =>
      have here : i = root := physical.2.1
      have unfinished : (node s i).finished = false := physical.2.2.2.1
      rw [here,terminal.rootDone] at unfinished
      contradiction
    | close =>
      obtain ⟨_,unfinished,_,inside,_⟩ := physical
      have here : i = root := inside.2.1
      rw [here,terminal.rootDone] at unfinished
      contradiction
    | block c =>
      obtain ⟨_,unfinished,_,inside,_⟩ := physical
      cases c with
      | begin =>
        have here : i = root := inside.2.1
        rw [here,terminal.rootDone] at unfinished
        contradiction
      | release =>
        obtain ⟨e,held,_⟩ := inside.2.2.2.2
        change (node s i).core.engagedVia = some e at held
        rw [(terminal.drained i).1] at held
        contradiction
  | send e p =>
    obtain ⟨tag,body⟩ := p
    have drained := terminal.drained (G.source e)
    obtain ⟨_,_,guard⟩ := physical
    cases body with
    | finish => exact .send e tag guard.2.2.2
    | ack bit =>
      obtain ⟨_,_,next,inside,_⟩ := guard
      have positive : 0 < (node s (G.source e)).core.acks e := inside.2.2.1
      rw [drained.2.2 e rfl] at positive
      omega
    | work job =>
      obtain ⟨_,next,inside,_⟩ := guard
      have empty := drained.2.1 e rfl
      cases job with
      | wake tag =>
        have queued : (node s (G.source e)).core.wakePending e = true := inside.2.2.2.1
        rw [empty.1] at queued
        contradiction
      | search payload =>
        obtain ⟨tail,queued,_⟩ := inside.2.2.2
        change (node s (G.source e)).core.search.work.pending e = payload :: tail at queued
        rw [empty.2.1] at queued
        contradiction
      | register bit =>
        obtain ⟨tail,queued,_⟩ := inside.2.2.2
        change (node s (G.source e)).core.registrationPending e = bit :: tail at queued
        rw [empty.2.2.1] at queued
        contradiction

private theorem terminal_core_and_epoch_step {s t : Config Node Edge} {a : Act Node Edge}
    (step : (network G root width).step s a t) (kind : TerminalStep G s t a) (i : Node) :
    (node t i).core = (node s i).core ∧ (node t i).epoch = (node s i).epoch := by
  by_cases actorHere : actor G a = i
  · subst i
    cases kind with
    | send e tag post =>
      simp only [actor]
      rw [post]
      exact ⟨rfl,rfl⟩
    | receive e tag post =>
      simp only [actor]
      rcases post with same | finished
      · rw [same]
        exact ⟨rfl,rfl⟩
      · rw [finished]
        exact ⟨rfl,rfl⟩
    | respond i d known fresh post =>
      simp only [actor]
      rw [post]
      exact ⟨rfl,rfl⟩
  · rw [other_endpoint step actorHere]
    exact ⟨rfl,rfl⟩

private theorem terminal_packets_preserved {frozen s t : Config Node Edge} {a : Act Node Edge}
    (terminal : Terminal G root frozen s) (step : (network G root width).step s a t)
    (kind : TerminalStep G s t a) :
    ∀ edge packet, packet ∈ transit t edge → packet.payload = .finish := by
  intro edge packet member
  have part : Participates (PointToPoint.fifo edge : Automaton (List Packet) (Act Node Edge))
      (transit s edge) a (transit t edge) := step.2 (.inr edge)
  cases kind with
  | send e tag post =>
    by_cases here : e = edge
    · subst e
      have appended : transit t edge = transit s edge ++ [⟨tag,.finish⟩] := by
        simpa [Participates,PointToPoint.port,LabeledFIFO.channel,SerialFIFO.single,SerialFIFO.channel] using part
      rw [appended,List.mem_append,List.mem_singleton] at member
      rcases member with earlier | rfl
      · exact terminal.packets _ _ earlier
      · rfl
    · have unchanged : transit t edge = transit s edge := by
        simpa [Participates,PointToPoint.port,LabeledFIFO.channel,here] using part
      exact terminal.packets _ _ (unchanged ▸ member)
  | receive e tag post =>
    by_cases here : e = edge
    · subst e
      have consumed : transit s edge = ⟨tag,.finish⟩ :: transit t edge := by
        simpa [Participates,PointToPoint.port,LabeledFIFO.channel,SerialFIFO.single,SerialFIFO.channel] using part
      exact terminal.packets _ _ (consumed.symm ▸ List.mem_cons_of_mem _ member)
    · have unchanged : transit t edge = transit s edge := by
        simpa [Participates,PointToPoint.port,LabeledFIFO.channel,here] using part
      exact terminal.packets _ _ (unchanged ▸ member)
  | respond i d known fresh post =>
    have unchanged : transit t edge = transit s edge := by
      simpa [Participates,PointToPoint.port,LabeledFIFO.channel] using part
    exact terminal.packets _ _ (unchanged ▸ member)

private theorem root_done_step {s t : Config Node Edge} {a : Act Node Edge}
    (step : (network G root width).step s a t) (done : (node s root).finished = true) :
    (node t root).finished = true := by
  by_cases here : actor G a = root
  · have localMove := actor_step step
    rw [here] at localMove
    rcases local_finish_change localMove with same | ⟨now,_⟩
    · exact same.trans done
    · exact now
  · rwa [other_endpoint step here]

theorem terminal_preserved {frozen s t : Config Node Edge} {a : Act Node Edge}
    (terminal : Terminal G root frozen s) (step : (network G root width).step s a t)
    (live : ∀ j, a ≠ .stop j) : Terminal G root frozen t := by
  have kind := terminal_step_kind terminal step live
  have fields (i : Node) := terminal_core_and_epoch_step step kind i
  refine ⟨root_done_step step terminal.rootDone,fun i => (fields i).1.trans (terminal.core i),
    fun i => (fields i).2.trans (terminal.epoch i),?_,terminal_packets_preserved terminal step kind⟩
  intro i
  unfold localDrained at *
  rw [(fields i).1]
  exact terminal.drained i

theorem terminal_from_root_finish (run : r.IsExecution (network G root width)) (noStops : NoStops r)
    {n : Nat} {t : Config Node Edge} (finish : r.events.get? n = some (.internal root .finish,t))
    (cut : ClosedCut G root (r.stateAt n)) :
    ∀ j > n, Terminal G root (r.stateAt n) (r.stateAt j) := by
  let s := r.stateAt n
  have base : Terminal G root s (r.stateAt (n+1)) := by
    have move := run.2 _ _ _ finish
    rw [Path.poststate finish]
    have localMove : localStep G root width root (node s root) (.internal root .finish) (node t root) :=
      actor_step move
    have post : node t root = finishHere (node s root) := localMove.2.2.2.2.2.2.2
    have same (i : Node) : (node t i).core = (node s i).core ∧ (node t i).epoch = (node s i).epoch := by
      by_cases atRoot : root = i
      · subst i
        rw [post]
        exact ⟨rfl,rfl⟩
      · change actor G (.internal root .finish : Act Node Edge) ≠ i at atRoot
        rw [other_endpoint move atRoot]
        exact ⟨rfl,rfl⟩
    refine ⟨by rw [post]; rfl,fun i => (same i).1,fun i => (same i).2,?_,?_⟩
    · intro i
      unfold localDrained
      rw [(same i).1]
      exact cut.drained i
    · intro e p member
      have part : Participates (PointToPoint.fifo e : Automaton (List Packet) (Act Node Edge))
          (transit s e) (.internal root .finish) (transit t e) := move.2 (.inr e)
      have unchanged : transit t e = transit s e := by
        simpa [Participates,PointToPoint.port,LabeledFIFO.channel] using part
      rw [unchanged,cut.empty] at member
      exact (List.not_mem_nil member).elim
  intro j after
  have later : n+1 ≤ j := after
  clear after
  induction j, later using Nat.le_induction with
  | base => exact base
  | succ j _ ih =>
    cases hit : r.events.get? j with
    | none => simpa [Path.stateAt,hit] using ih
    | some event =>
      obtain ⟨a,u⟩ := event
      rw [Path.poststate hit]
      exact terminal_preserved ih (run.2 _ _ _ hit) (fun i equal => noStops j i u (equal ▸ hit))


end DistributedAlgorithms.HybridBFS.Epochs

