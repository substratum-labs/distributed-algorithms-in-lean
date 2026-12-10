import DistributedAlgorithms.IOA.AsyncHybridBFSIntegratedLiveness

namespace DistributedAlgorithms.HybridBFS.Integrated

open IOA
open AsyncSpanningTree (Wiring)
open scoped BigOperators

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {b : Block}
variable {old : Node → Option Nat} {parents : Node → Option Edge}

private theorem work_keeps_start_and_report (i : Node) (e : Edge) (job : Job) (s : LocalState Edge) :
    (s.search.started = true → (perform G b old parents i e job s).search.started = true) ∧
      (perform G b old parents i e job s).reported = s.reported := by
  cases job with
  | search | register => exact ⟨id,rfl⟩
  | wake tag =>
    change _ ∧ (if tag = b.base ∧ parents i = some e then activate G b old i s else s).reported = _
    by_cases allowed : tag = b.base ∧ parents i = some e
    · have flags : (activate G b old i s).search.started = true ∧
          (activate G b old i s).reported = s.reported := by
        unfold activate
        split
        · exact ⟨by assumption,rfl⟩
        · exact ⟨rfl,rfl⟩
      simpa [perform,allowed] using And.intro (fun _ : s.search.started = true => flags.1) flags.2
    · simp [perform,allowed]

private theorem receive_controls_le {s t : LocalState Edge} {i : Node} {e : Edge} {f : Frame}
    (step : localStep G root b old parents i s (.receive e f) t) :
    remainingControls t ≤ remainingControls s + 1 := by
  cases f with
  | acknowledgment =>
    obtain ⟨_,rfl⟩ := step
    exact Nat.le_succ _
  | work job =>
    obtain ⟨_,rfl⟩ := step
    unfold receiveWork
    split
    · exact Nat.le_succ _
    · have post := work_keeps_start_and_report (G := G) (b := b) (old := old) (parents := parents) i e job s
      let q := perform G b old parents i e job s
      have depth : (if q.search.started then (0 : Nat) else 1) ≤ if s.search.started then 0 else 1 := by
        cases oldStart : s.search.started
        · cases newStart : q.search.started <;> decide
        · have newStart := post.1 oldStart
          change q.search.started = true at newStart
          simp [newStart]
      have report : q.reported = s.reported := post.2
      have started : (engageOrAck G root i e q).search.started = q.search.started := by
        unfold engageOrAck
        split <;> rfl
      have reported : (engageOrAck G root i e q).reported = q.reported := by
        unfold engageOrAck
        split <;> rfl
      change remainingControls (engageOrAck G root i e q) ≤ _
      unfold remainingControls
      rw [started,reported,report]
      have engagement : (if (engageOrAck G root i e q).engagedVia.isSome then (1 : Nat) else 0) ≤ 1 := by
        split <;> decide
      omega

private theorem send_controls_equal {s t : LocalState Edge} {i : Node} {e : Edge} {f : Frame}
    (step : localStep G root b old parents i s (.send e f) t) :
    remainingControls t = remainingControls s := by
  cases f with
  | acknowledgment => obtain ⟨_,_,_,rfl⟩ := step; rfl
  | work job => cases job <;> obtain ⟨_,_,_,_,_,rfl⟩ := step <;> rfl

private theorem one_index_sum {I : Type} [Fintype I] [DecidableEq I]
    {f g : I → Nat} (i : I) (same : ∀ j, j ≠ i → f j = g j) :
    (∑ j, f j) + g i = (∑ j, g j) + f i := by
  let rest := (Finset.univ : Finset I).erase i
  have sameRest : ∑ j ∈ rest, f j = ∑ j ∈ rest, g j := by
    apply Finset.sum_congr rfl
    intro j member
    exact same j (Finset.mem_erase.mp member).1
  have leftSplit : (∑ j ∈ rest, f j) + f i = ∑ j, f j :=
    Finset.sum_erase_add _ _ (Finset.mem_univ i)
  have rightSplit : (∑ j ∈ rest, g j) + g i = ∑ j, g j :=
    Finset.sum_erase_add _ _ (Finset.mem_univ i)
  omega

variable [Fintype Node] [Fintype Edge]

private def wireSize (s : Config Node Edge) : Nat := ∑ e, (transit s e).length

private def sent : Act Node Edge → Nat
  | .send _ _ => 1
  | _ => 0

private def received : Act Node Edge → Nat
  | .receive _ _ => 1
  | _ => 0

omit [Fintype Node] in
private theorem wire_change {s t : Config Node Edge} {a : Act Node Edge}
    (step : (network G root b old parents).step s a t) :
    wireSize t + received a = wireSize s + sent a := by
  cases a with
  | invoke _ x => exact x.elim
  | send e f =>
    have balance := one_index_sum (f := fun d => (transit t d).length)
      (g := fun d => (transit s d).length) e (fun d other => by
        rw [other_channel step (by simp [channelPort,Ne.symm other])])
    rw [append_frame step,List.length_append,List.length_singleton] at balance
    simp only [wireSize,sent,received,Nat.add_zero]
    omega
  | receive e f =>
    have balance := one_index_sum (f := fun d => (transit t d).length)
      (g := fun d => (transit s d).length) e (fun d other => by
        rw [other_channel step (by simp [channelPort,Ne.symm other])])
    rw [remove_frame step,List.length_cons] at balance
    simp only [wireSize,sent,received,Nat.add_zero]
    omega
  | internal | stop | respond =>
    unfold wireSize
    simp only [sent,received,Nat.add_zero]
    apply Finset.sum_congr rfl
    intro e _
    rw [other_channel step (by simp [channelPort])]

private def eventPotential (s : Config Node Edge) : Nat :=
  controlMeasure s + 2 * wireSize s

private theorem event_potential_step {s t : Config Node Edge} {a : Act Node Edge}
    (step : (network G root b old parents).step s a t) (live : ∀ j, a ≠ .stop j) :
    eventPotential t + 1 ≤ eventPotential s + 3 * sent a := by
  have balance := wire_change step
  have localMove := actor_step step
  have sum := one_index_sum (f := fun i => remainingControls (node t i))
    (g := fun i => remainingControls (node s i)) (actor G a)
    (fun i other => by rw [other_endpoint step (Ne.symm other)])
  change controlMeasure t + _ = controlMeasure s + _ at sum
  unfold eventPotential
  cases a with
  | invoke _ x => exact x.elim
  | stop j => exact (live j rfl).elim
  | send e f =>
    have unchanged := send_controls_equal localMove
    simp only [sent,received,Nat.add_zero] at balance ⊢
    omega
  | receive e f =>
    have bounded := receive_controls_le localMove
    simp only [sent,received,Nat.add_zero] at balance ⊢
    omega
  | internal | respond =>
    have decreases := control_measure_drops step (by simp [channelPort]) live
    simp only [sent,received,Nat.add_zero] at balance ⊢
    omega

/-- A block with S sends can perform at most 2N+3S actual events.
Receives consume wire occupancy and can create at most one future release. -/
theorem present_block_event_count {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G root b old parents)) (live : NoStops r)
    (n : Nat) (present : ∀ k < n, (r.events.get? k).isSome) :
    n ≤ 2 * Fintype.card Node + 3 * PointToPoint.sendCount r n := by
  have bound : eventPotential (r.stateAt n) + n ≤
      2 * Fintype.card Node + 3 * PointToPoint.sendCount r n := by
    induction n with
    | zero =>
      have locals (i : Node) : node (r.stateAt 0) i = makeInitial G old parents i := run.1 (.inl i)
      have wires (e : Edge) : transit (r.stateAt 0) e = [] := run.1 (.inr e)
      simp [eventPotential,controlMeasure,wireSize,remainingControls,locals,wires,makeInitial,
        PointToPoint.sendCount,Word.count,Nat.mul_comm]
    | succ n ih =>
      have before := ih (fun k earlier => present k (earlier.trans (Nat.lt_succ_self n)))
      obtain ⟨⟨a,t⟩,hit⟩ := Option.isSome_iff_exists.mp (present n (Nat.lt_succ_self n))
      have moves := event_potential_step (run.2 _ _ _ hit) (fun i same => live n i t (same ▸ hit))
      rw [Path.poststate hit]
      cases a <;> simp [PointToPoint.sendCount,Word.count_succ,hit,sent] at before moves ⊢ <;> omega
  omega


end DistributedAlgorithms.HybridBFS.Integrated

