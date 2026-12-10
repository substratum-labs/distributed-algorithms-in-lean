import DistributedAlgorithms.IOA.AsyncGHSSettledQuietMaster

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Whenever a process `i` has a nonempty outbox at step `k`, no `.internal i ()`
step can fire at `k` (since `localStep` requires `outbox = []`), so `i`'s
installed `level` is preserved across step `k`. -/
theorem nonempty_outbox_step_preserves_level
    (run : r.IsExecution (network W.toLinks)) {i k}
    (nonempty : (r.stateAt k (.inl i)).outbox ≠ []) :
    (r.stateAt (k + 1) (.inl i)).level = (r.stateAt k (.inl i)).level := by
  cases ev : r.events.get? k with
  | none => simp [Path.stateAt,ev]
  | some pair =>
    obtain ⟨act,t⟩ := pair
    have post : r.stateAt (k + 1) = t := by simp [Path.stateAt,ev]
    rw [post]
    have step := run.2 k act t ev
    by_cases part : (process W.toLinks i).role act = .absent
    · have same := step.2 (.inl i)
      simp [Participates,PointToPoint.family,endpoints,part] at same
      rw [same]
    · have hs' : (process W.toLinks i).step (r.stateAt k (.inl i)) act (t (.inl i)) := by
        have h := step.2 (.inl i)
        simpa [Participates,PointToPoint.family,endpoints,part] using h
      have hs : localStep W.toLinks i (r.stateAt k (.inl i)) act (t (.inl i)) := hs'
      cases act with
      | invoke j x =>
        obtain ⟨_,hpost⟩ := hs
        rw [hpost]
        unfold wakeInput
        cases hst : (r.stateAt k (.inl i)).stopped
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases hph : (r.stateAt k (.inl i)).phase with
          | asleep =>
            have emp := (sleeping_quiet_at run k i hph).1
            exact (nonempty emp).elim
          | searching | settled | halted => simp [wake,hph]
        · simp
      | respond _ x => exact x.elim
      | stop j =>
        obtain ⟨_,hpost⟩ := hs
        rw [hpost]
      | send p m =>
        obtain ⟨_,_,_,hpost⟩ := hs
        rw [hpost.2]
      | receive p m =>
        obtain ⟨_,hpost⟩ := hs
        rw [hpost]
      | internal j u =>
        exact (nonempty hs.2.2.2.2.1).elim

/-- If a process's outbox remains nonempty throughout `[first, stop)`, its
installed `level` is identical at `stop` and `first`. -/
theorem nonempty_outbox_window_preserves_level
    (run : r.IsExecution (network W.toLinks)) {i first stop}
    (le : first ≤ stop)
    (nonempty : ∀ k, first ≤ k → k < stop → (r.stateAt k (.inl i)).outbox ≠ []) :
    (r.stateAt stop (.inl i)).level = (r.stateAt first (.inl i)).level := by
  induction stop, le using Nat.le_induction with
  | base => rfl
  | succ m le ih =>
    have stepEq := nonempty_outbox_step_preserves_level run (nonempty m le (Nat.lt_succ_self m))
    rw [stepEq]
    exact ih (fun k hk1 hk2 => nonempty k hk1 (hk2.trans (Nat.lt_succ_self m)))

/-- If `(p, m)` is in `i`'s outbox at `first` and `stop ≥ first` is any step
before or at the first disappearance of `(p, m)` from `i`'s outbox, then `i`'s
`level` at `stop` equals its `level` at `first`. -/
theorem queued_packet_until_first_send_preserves_level
    (run : r.IsExecution (network W.toLinks)) {i first stop p m}
    (le : first ≤ stop)
    (present : ∀ k, first ≤ k → k < stop → (p,m) ∈ (r.stateAt k (.inl i)).outbox) :
    (r.stateAt stop (.inl i)).level = (r.stateAt first (.inl i)).level :=
  nonempty_outbox_window_preserves_level run le fun k hk1 hk2 empty => by
    have hmem := present k hk1 hk2
    rw [empty] at hmem
    contradiction

/-- When `CoreAnnouncementAt` occurs at `birth` on `W.reverse core` (an
equal-level `receiveConnect` service at `W.target core`), `W.target core`'s
level at `birth + 1` equals its level at `birth`, and its outbox at `birth + 1`
contains `(W.reverse core, .initiate (level + 1) (W.weight core) .searching)`.
Consequently, at the first physical send `a ≥ birth + 1` of that packet,
`CountedSearchSend r (W.target core) a` is impossible (`level + 1 ≠ level`). -/
theorem core_birth_first_send_not_counted
    (run : r.IsExecution (network W.toLinks)) {core birth a tx}
    (ann : CoreAnnouncementAt W.toLinks r (W.reverse core) birth
      ((r.stateAt birth (.inl (W.target core))).level + 1))
    (after : birth + 1 ≤ a)
    (stillQueued : ∀ k, birth + 1 ≤ k → k < a →
      (W.reverse core,.initiate ((r.stateAt birth (.inl (W.target core))).level + 1)
        (W.weight core) .searching) ∈ (r.stateAt k (.inl (W.target core))).outbox)
    (sent : r.events.get? a =
      some (.send (W.reverse core)
        (.initiate ((r.stateAt birth (.inl (W.target core))).level + 1)
          (W.weight core) .searching),tx)) :
    ¬ CountedSearchSend (G := W.toLinks) r (W.target core) a := by
  intro counted
  obtain ⟨p,l,f,t,evC,_,levEq⟩ := counted
  rw [sent] at evC
  have ⟨⟨_,hl,_⟩,_⟩ : (W.reverse core = p ∧
      (r.stateAt birth (.inl (W.target core))).level + 1 = l ∧
      W.weight core = f) ∧ tx = t := by
    simpa using evC
  have levAtA : (r.stateAt a (.inl (W.target core))).level =
      (r.stateAt (birth + 1) (.inl (W.target core))).level :=
    queued_packet_until_first_send_preserves_level run after stillQueued
  obtain ⟨remote,rest,afterSt,atService,head,marked,ready,rank⟩ := ann
  have postBirth : r.stateAt (birth + 1) = afterSt := by simp [Path.stateAt,atService]
  have levAtBirth1 : (r.stateAt (birth + 1) (.inl (W.target core))).level =
      (r.stateAt birth (.inl (W.target core))).level := by
    rw [postBirth, ← W.source_reverse core, service_head_effect run.2 atService head]
    change (receiveConnect (W.incident (W.source (W.reverse core))) W.weight
      {r.stateAt birth (.inl (W.source (W.reverse core))) with inbox := rest}
      (W.reverse core) remote).level = _
    unfold receiveConnect
    dsimp only
    rw [ite_eq_right (Nat.not_lt_of_ge ready), ite_eq_right marked]
    simp only [emit]
    have h := Nat.add_right_cancel rank.symm
    exact h.trans (by rw [W.source_reverse])
  omega


end DistributedAlgorithms.GHS.Protocol

