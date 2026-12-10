import DistributedAlgorithms.IOA.AsyncHybridBFSEpochCausality

namespace DistributedAlgorithms.HybridBFS.Epochs

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {width : Nat}

private theorem receive_finished_cases (i : Node) (e : Edge) (p : Packet) (s : Local Edge) :
    (receivePacket G root width i e p s).finished = s.finished ∨
    (p.payload = .finish ∧ i ≠ root ∧ s.epoch = p.epoch ∧
      s.core.search.work.parent = some e ∧ (receivePacket G root width i e p s).finished = true) := by
  classical
  by_cases disabled : (s.core.stopped || s.finished) = true
  · exact Or.inl (by simp [receivePacket,disabled])
  · obtain ⟨tag,body⟩ := p
    cases body with
    | finish =>
      by_cases accepted : i ≠ root ∧ s.epoch = tag ∧ s.core.search.work.parent = some e ∧ localDrained G i s
      · exact Or.inr ⟨rfl,accepted.1,accepted.2.1,accepted.2.2.1,
          by simp [receivePacket,disabled,accepted,finishHere]⟩
      · exact Or.inl (by simp [receivePacket,disabled,accepted])
    | ack flag =>
      by_cases same : tag = s.epoch <;>
        exact Or.inl (by simp [receivePacket,disabled,same])
    | work job =>
      by_cases same : tag = s.epoch
      · exact Or.inl (by simp [receivePacket,disabled,same,acceptWork])
      · by_cases admitted : s.epoch < tag ∧ i ≠ root ∧ localDrained G i s
        · have both : s.core.stopped = false ∧ s.finished = false := by simpa using disabled
          exact Or.inl (by simp [receivePacket,both.1,both.2,same,admitted,acceptWork,reset])
        · exact Or.inl (by simp [receivePacket,disabled,same,admitted])

theorem local_finish_change {i : Node} {s t : Local Edge} {a : Act Node Edge}
    (step : localStep G root width i s a t) :
    t.finished = s.finished ∨
      (t.finished = true ∧
        ((a = .internal i .finish ∧ i = root ∧ s.core.reported = true ∧ s.found = false) ∨
          ∃ e p, a = .receive e p ∧ p.payload = .finish ∧ i ≠ root ∧
            s.epoch = p.epoch ∧ s.core.search.work.parent = some e)) := by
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
    rcases receive_finished_cases (G := G) (root := root) (width := width) i e p s with same |
      ⟨finish,notRoot,tag,parent,became⟩
    · exact Or.inl same
    · exact Or.inr ⟨became,Or.inr ⟨e,p,rfl,finish,notRoot,tag,parent⟩⟩
  | internal j cmd =>
    cases cmd with
    | block command => obtain ⟨_,_,_,_,rfl⟩ := step; exact Or.inl rfl
    | close => obtain ⟨_,_,_,_,rfl⟩ := step; exact Or.inl rfl
    | advance =>
      obtain ⟨_,_,_,unfinished,_,_,_,rfl⟩ := step
      exact Or.inl unfinished.symm
    | finish =>
      obtain ⟨rfl,atRoot,_,_,closed,found,_,rfl⟩ := step
      exact Or.inr ⟨rfl,Or.inl ⟨rfl,atRoot,closed,found⟩⟩

private theorem finished_persists_step {s t : Config Node Edge} {a : Act Node Edge}
    (move : (network G root width).step s a t) {i : Node}
    (finished : (node s i).finished = true) : (node t i).finished = true := by
  by_cases here : actor G a = i
  · subst i
    rcases local_finish_change (actor_step move) with stays | ⟨became,_⟩
    · exact stays.trans finished
    · exact became
  · rwa [other_endpoint move here]

theorem finished_persists {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G root width)) {i : Node} {m n : Nat}
    (later : m ≤ n) (finished : (node (r.stateAt m) i).finished = true) :
    (node (r.stateAt n) i).finished = true := by
  induction n, later using Nat.le_induction with
  | base => exact finished
  | succ n _ ih =>
    cases hit : r.events.get? n with
    | none => simpa [Path.stateAt,hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      rw [Path.poststate hit]
      exact finished_persists_step (run.2 _ _ _ hit) ih

/-- Every local finished flag comes after a genuine root finish action.
A nonroot receives a matching tagged packet on its stored parent port. -/
theorem finish_flag_has_root_event {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G root width)) (n : Nat) :
    ∀ i, (node (r.stateAt n) i).finished = true →
      ∃ k < n, ∃ t, r.events.get? k = some (.internal root .finish,t) := by
  induction n using Nat.strong_induction_on with
  | ind n previous =>
    cases n with
    | zero =>
      intro i finished
      have initialized : node (r.stateAt 0) i = initial G root i := run.1 (.inl i)
      simp [initialized,initial] at finished
    | succ n =>
      intro i finished
      cases hit : r.events.get? n with
      | none =>
        obtain ⟨k,earlier,t,rootHit⟩ := previous n (Nat.lt_succ_self n) i
          (by simpa [Path.stateAt,hit] using finished)
        exact ⟨k,earlier.trans (Nat.lt_succ_self n),t,rootHit⟩
      | some event =>
        obtain ⟨a,t⟩ := event
        rw [Path.poststate hit] at finished
        have move := run.2 _ _ _ hit
        by_cases here : actor G a = i
        · have step := actor_step move
          rw [here] at step
          rcases local_finish_change step with same | ⟨_,actual⟩
          · obtain ⟨k,earlier,s,rootHit⟩ := previous n (Nat.lt_succ_self n) i (same.symm.trans finished)
            exact ⟨k,earlier.trans (Nat.lt_succ_self n),s,rootHit⟩
          · rcases actual with ⟨atEvent,isRoot,_,_⟩ | ⟨e,p,atEvent,body,_,_,_⟩
            · exact ⟨n,Nat.lt_succ_self n,t,by simpa [atEvent,isRoot] using hit⟩
            · subst a
              obtain ⟨j,earlier,s,sent,_⟩ := PointToPoint.network_receive_has_earlier_send
                (endpoints G root width) r e run hit
              have sourceMove := actor_step (run.2 _ _ _ sent)
              have guard := sourceMove.2.2
              rw [body] at guard
              have sourceFinished : (node (r.stateAt j) (G.source e)).finished = true := guard.2.1
              obtain ⟨k,rootEarlier,post,rootHit⟩ := previous j
                (earlier.trans (Nat.lt_succ_self n)) (G.source e) sourceFinished
              exact ⟨k,rootEarlier.trans (earlier.trans (Nat.lt_succ_self n)),post,rootHit⟩
        · have old := (congrArg Local.finished (other_endpoint move here)).symm.trans finished
          obtain ⟨k,earlier,s,rootHit⟩ := previous n (Nat.lt_succ_self n) i old
          exact ⟨k,earlier.trans (Nat.lt_succ_self n),s,rootHit⟩

theorem actual_output_after_root_finish {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G root width)) {n : Nat} {i : Node} {d : Nat} {t : Config Node Edge}
    (hit : r.events.get? n = some (.respond i d,t)) :
    (node (r.stateAt n) i).core.search.work.distance = some d ∧
      ∃ k < n, ∃ s, r.events.get? k = some (.internal root .finish,s) := by
  have step := actor_step (run.2 _ _ _ hit)
  exact ⟨step.2.2.2.2.1,finish_flag_has_root_event run n i step.2.2.1⟩


end DistributedAlgorithms.HybridBFS.Epochs

