import DistributedAlgorithms.IOA.TimedConsensusLowerBound

open DistributedAlgorithms.IOA.TimedConsensusLowerBound

noncomputable section

private def timing : TimingParams := ⟨1, 1, 3 / 2, by norm_num, by norm_num, by norm_num⟩
private def cadence : Cadence timing := Cadence.upperEndpoint timing

private theorem block0 : blockStepIndices timing cadence 0 = [0, 1] := by
  rw [blockStepIndices_eq_range', blockStart_zero]
  have h : blockStart timing cadence 1 = 2 := by
    change ⌈((1 : ℕ) : ℝ) * (3 / 2) / 1⌉₊ = 2
    exact (Nat.ceil_eq_iff (by decide : 2 ≠ 0)).2 (by norm_num)
  rw [h]
  rfl

private theorem block1 : blockStepIndices timing cadence 1 = [2] := by
  rw [blockStepIndices_eq_range']
  have h1 : blockStart timing cadence 1 = 2 := by
    change ⌈((1 : ℕ) : ℝ) * (3 / 2) / 1⌉₊ = 2
    exact (Nat.ceil_eq_iff (by decide : 2 ≠ 0)).2 (by norm_num)
  have h2 : blockStart timing cadence 2 = 3 := by
    change ⌈((2 : ℕ) : ℝ) * (3 / 2) / 1⌉₊ = 3
    exact (Nat.ceil_eq_iff (by decide : 3 ≠ 0)).2 (by norm_num)
  rw [h1, h2]
  rfl

-- A cadence that does not divide d still assigns each step to exactly one block.
example : 1 ∈ blockStepIndices timing cadence 0 ∧
    1 ∉ blockStepIndices timing cadence 1 ∧ 2 ∈ blockStepIndices timing cadence 1 := by
  simp [block0, block1]

private def sender : LocalProgram 3 Bool Nat where
  init _ _ := false
  deliver _ s _ := s
  step _ s :=
    if s then ⟨true, [⟨1, 30⟩], some true⟩
    else ⟨true, [⟨1, 10⟩, ⟨2, 20⟩], none⟩

private def initial : Prefix 3 0 := quiet (fun _ => false) 0
private theorem fresh : initial.exec.stop 0 = none := rfl
private def interrupted : Execution 3 := (initial.crash 0 fresh 2).exec

private theorem nominal :
    (simBlock sender timing cadence initial.exec 0 0).nominalSends =
      [⟨0, 0, 1, 10⟩, ⟨0, 0, 2, 20⟩, ⟨1, 1, 1, 30⟩] := by
  simp only [initial, simBlock, evalInitBlock, block0, runSteps, runOneStep, sender]
  norm_num [cadence, Cadence.upperEndpoint, timing]

private theorem emitted :
    emittedSends sender timing cadence interrupted 0 0 = [⟨0, 0, 1, 10⟩, ⟨0, 0, 2, 20⟩] := by
  unfold interrupted
  rw [emittedSends_crash sender timing cadence initial 0 fresh 2 0]
  simp [nominal]

-- A crash preserves the earlier packet to the same recipient, not the omitted packet.
example : ((emittedSends sender timing cadence interrupted 0 0).filter
      (fun msg => decide (msg.dst = 1))).map TimedSend.payload = [10] := by
  rw [emitted]
  decide

-- A send at time zero can arrive exactly at the first delivery boundary.
example : ∃ msg ∈ batchDeliveries sender timing cadence interrupted 0 1,
    msg.sendTime = 0 ∧ msg.recvTime = timing.d ∧ msg.payload = 10 := by
  refine ⟨⟨0, 0, timing.d, 10⟩, ?_, rfl, rfl, rfl⟩
  unfold batchDeliveries deliveredBatch
  rw [show List.finRange 3 = [0, 1, 2] by decide]
  simp [concatMap, channelDeliveries, emitted]

-- A nominal decision at the interrupted step isn't emitted.
example : ¬ DecisionEventIn sender timing cadence interrupted 0 0 ⟨true, 1, 1⟩ := by
  intro h
  have stopped : interrupted.stop 0 = some 0 := rfl
  have tooEarly := h.2 stopped
  change (1 : ℝ) < crashTime timing 0 2
    (simBlock sender timing cadence (initial.crash 0 fresh 2).exec 0 0).nominalSends at tooEarly
  change (1 : ℝ) < crashTime timing 0 2
    (simBlock sender timing cadence (initial.exec.crash 0 0 fresh 2) 0 0).nominalSends at tooEarly
  rw [simBlock_before_crash sender timing cadence initial.exec 0 fresh 2 le_rfl, nominal] at tooEarly
  norm_num [crashTime] at tooEarly

#print axioms step_spacing_legal
#print axioms exists_unique_block_for_step
#print axioms crashTime_in_block
#print axioms sent_prefix_le_crashTime
#print axioms delivered_delay_bounds
#print axioms directed_fifo_through_block
#print axioms cut_step_link
#print axioms clean_infinite_continuation
#print axioms block_chain
#print axioms timed_consensus_no_early_decision
#print axioms timed_consensus_lower_bound
#print axioms no_strict_deadline_before_f_plus_one_d
#print axioms no_deadline_lt_f_plus_one_d
