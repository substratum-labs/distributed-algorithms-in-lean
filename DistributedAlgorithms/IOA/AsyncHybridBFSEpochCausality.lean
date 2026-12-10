import DistributedAlgorithms.IOA.AsyncHybridBFSEpochs

namespace DistributedAlgorithms.HybridBFS.Epochs

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {width : Nat}

def actor (G : Wiring Node Edge) : Act Node Edge → Node
  | .send e _ => G.source e
  | .receive e _ => G.target e
  | .internal i _ | .respond i _ | .stop i | .invoke i _ => i

theorem actor_step {s t : Config Node Edge} {a : Act Node Edge}
    (move : (network G root width).step s a t) :
    localStep G root width (actor G a) (node s (actor G a)) a (node t (actor G a)) := by
  have step : Participates (process G root width (actor G a))
      (node s (actor G a)) a (node t (actor G a)) := move.2 (.inl (actor G a))
  cases a with
  | invoke _ x => exact x.elim
  | send | receive | internal | respond | stop =>
    simpa [Participates,actor,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener] using step

theorem other_endpoint {s t : Config Node Edge} {a : Act Node Edge}
    (move : (network G root width).step s a t) {i : Node} (other : actor G a ≠ i) :
    node t i = node s i := by
  have step : Participates (process G root width i) (node s i) a (node t i) :=
    move.2 (.inl i)
  cases a with
  | invoke _ x => exact x.elim
  | send | receive | internal | respond | stop =>
    simp only [actor] at other
    simpa [Participates,actor,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener,other] using step

private theorem received_epoch_cases (i : Node) (e : Edge) (p : Packet) (s : Local Edge) :
    (receivePacket G root width i e p s).epoch = s.epoch ∨
    (s.epoch < p.epoch ∧ i ≠ root ∧ (receivePacket G root width i e p s).epoch = p.epoch) := by
  classical
  by_cases disabled : (s.core.stopped || s.finished) = true
  · exact Or.inl (by simp [receivePacket,disabled])
  · obtain ⟨tag,body⟩ := p
    cases body with
    | finish =>
      by_cases accepted : i ≠ root ∧ s.epoch = tag ∧ s.core.search.work.parent = some e ∧
          localDrained G i s <;>
        exact Or.inl (by simp [receivePacket,disabled,accepted,finishHere])
    | ack flag =>
      by_cases same : tag = s.epoch <;>
        exact Or.inl (by simp [receivePacket,disabled,same])
    | work job =>
      by_cases same : tag = s.epoch
      · exact Or.inl (by simp [receivePacket,disabled,same,acceptWork])
      · by_cases admitted : s.epoch < tag ∧ i ≠ root ∧ localDrained G i s
        · exact Or.inr ⟨admitted.1,admitted.2.1,
            by simp [receivePacket,disabled,same,admitted,acceptWork,reset]⟩
        · exact Or.inl (by simp [receivePacket,disabled,same,admitted])

/-- Only a local root advance or an actual newer receipt can move an epoch.
The latter case cannot be used by the root. -/
theorem local_epoch_change {i : Node} {s t : Local Edge} {a : Act Node Edge}
    (step : localStep G root width i s a t) :
    t.epoch = s.epoch ∨
      (a = .internal i .advance ∧ i = root ∧ t.epoch = s.epoch+1 ∧
        s.core.reported = true ∧ s.found = true) ∨
      ∃ e p, a = .receive e p ∧ s.epoch < p.epoch ∧ i ≠ root ∧ t.epoch = p.epoch := by
  cases a with
  | invoke _ impossible => exact impossible.elim
  | stop => obtain ⟨_,rfl⟩ := step; exact Or.inl rfl
  | respond => obtain ⟨_,_,_,_,_,rfl⟩ := step; exact Or.inl rfl
  | send e p =>
    obtain ⟨_,_,step⟩ := step
    cases p with
    | mk tag body =>
      cases body with
      | work job => obtain ⟨_,next,_,rfl⟩ := step; exact Or.inl rfl
      | ack bit => obtain ⟨_,_,next,_,rfl⟩ := step; exact Or.inl rfl
      | finish => obtain ⟨_,_,_,rfl⟩ := step; exact Or.inl rfl
  | receive e p =>
    obtain ⟨_,rfl⟩ := step
    rcases received_epoch_cases (G := G) (root := root) (width := width) i e p s with stays | ⟨greater,notRoot,next⟩
    · exact Or.inl stays
    · exact Or.inr (Or.inr ⟨e,p,rfl,greater,notRoot,next⟩)
  | internal j cmd =>
    cases cmd with
    | block command => obtain ⟨_,_,_,_,rfl⟩ := step; exact Or.inl rfl
    | close => obtain ⟨_,_,_,_,rfl⟩ := step; exact Or.inl rfl
    | finish => obtain ⟨_,_,_,_,_,_,_,rfl⟩ := step; exact Or.inl rfl
    | advance =>
      obtain ⟨rfl,atRoot,_,_,closed,found,_,rfl⟩ := step
      exact Or.inr (Or.inl ⟨rfl,atRoot,rfl,closed,found⟩)

theorem epochs_monotone_step {s t : Config Node Edge} {a : Act Node Edge}
    (move : (network G root width).step s a t) (i : Node) :
    (node s i).epoch ≤ (node t i).epoch := by
  by_cases here : actor G a = i
  · subst i
    rcases local_epoch_change (actor_step move) with same | ⟨_,_,next,_,_⟩ | ⟨e,p,_,greater,_,next⟩
    · omega
    · omega
    · omega
  · rw [other_endpoint move here]

theorem actual_epochs_monotone {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G root width)) (i : Node) {m n : Nat} (before : m ≤ n) :
    (node (r.stateAt m) i).epoch ≤ (node (r.stateAt n) i).epoch := by
  induction n, before using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    cases hit : r.events.get? n with
    | none => simpa [Path.stateAt,hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      rw [Path.poststate hit]
      exact ih.trans (epochs_monotone_step (run.2 _ _ _ hit) i)

theorem actual_root_epoch_change {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G root width))
    {n : Nat} {a : Act Node Edge} {t : Config Node Edge}
    (hit : r.events.get? n = some (a,t))
    (different : (node t root).epoch ≠ (node (r.stateAt n) root).epoch) :
    a = .internal root .advance ∧
      (node t root).epoch = (node (r.stateAt n) root).epoch+1 ∧
      (node (r.stateAt n) root).core.reported = true ∧ (node (r.stateAt n) root).found = true := by
  have move := run.2 _ _ _ hit
  by_cases here : actor G a = root
  · have step := actor_step move
    rw [here] at step
    rcases local_epoch_change step with same | ⟨advance,_,next,closed,found⟩ | ⟨_,_,_,_,notRoot,_⟩
    · exact (different same).elim
    · exact ⟨advance,next,closed,found⟩
    · exact (notRoot rfl).elim
  · exact (different (congrArg Local.epoch (other_endpoint move here))).elim

/-- Every actual received tag was already authorized by the root's phase.
This uses real FIFO send provenance and does not assume phase coherence. -/
theorem epoch_bounded_by_root {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G root width)) (n : Nat) :
    ∀ i, (node (r.stateAt n) i).epoch ≤ (node (r.stateAt n) root).epoch := by
  induction n using Nat.strong_induction_on with
  | ind n previous =>
    cases n with
    | zero =>
      intro i
      have initialAt (j : Node) : node (r.stateAt 0) j = initial G root j := run.1 (.inl j)
      rw [initialAt i, initialAt root]
      exact le_rfl
    | succ n =>
      intro i
      cases hit : r.events.get? n with
      | none => simpa [Path.stateAt,hit] using previous n (Nat.lt_succ_self n) i
      | some event =>
        obtain ⟨a,t⟩ := event
        by_cases atRoot : i = root
        · subst i
          exact le_rfl
        · rw [Path.poststate hit]
          have move := run.2 _ _ _ hit
          have rootMono := epochs_monotone_step move root
          by_cases here : actor G a = i
          · have step := actor_step move
            rw [here] at step
            rcases local_epoch_change step with same | ⟨_,isRoot,_,_,_⟩ | ⟨e,p,recv,_,_,post⟩
            · exact (same.le.trans (previous n (Nat.lt_succ_self n) i)).trans rootMono
            · exact (atRoot isRoot).elim
            · subst a
              obtain ⟨k,earlier,s,sent,_⟩ := PointToPoint.network_receive_has_earlier_send
                (endpoints G root width) r e run hit
              have sentStep := actor_step (run.2 _ _ _ sent)
              have tag := sentStep.2.1
              rw [post,tag]
              exact ((previous k (earlier.trans (Nat.lt_succ_self n)) _).trans
                (actual_epochs_monotone run root earlier.le)).trans rootMono
          · rw [other_endpoint move here]
            exact (previous n (Nat.lt_succ_self n) i).trans rootMono


end DistributedAlgorithms.HybridBFS.Epochs

