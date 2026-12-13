import DistributedAlgorithms.IOA.AsyncFailureDetectorConsensus

open DistributedAlgorithms.IOA.AsyncFailureDetector

/-- Completeness alone admits false suspicion of correct processes forever. -/
example : ∃ h : History 2, h.StrongCompleteness ∧ ¬ h.EventualWeakAccuracy := by
  let h : History 2 := ⟨fun _ _ => True, fun _ _ => trivial, fun _ _ _ => True⟩
  refine ⟨h, fun p hp => (hp (fun _ => trivial)).elim, ?_⟩
  rintro ⟨p, _, T, hT⟩
  exact hT T le_rfl p trivial trivial

/-- Accuracy alone can coexist with a detector that ignores a crash. -/
example : ∃ h : History 2, h.StrongAccuracy ∧ ¬ h.StrongCompleteness := by
  let h : History 2 := ⟨fun _ p => p = 0, fun _ hp => hp, fun _ _ _ => False⟩
  refine ⟨h, fun _ _ _ _ _ hn => hn, ?_⟩
  intro hc
  obtain ⟨T, hT⟩ := hc 1 (fun hp => (by decide : (1 : Fin 2) ≠ 0) (hp 0)) 0
    (fun _ => rfl)
  exact hT T le_rfl

/-- A transient false suspicion separates eventual from perpetual accuracy. -/
example : ∃ h : History 2, h.EventualStrongAccuracy ∧ ¬ h.WeakAccuracy := by
  let h : History 2 := ⟨fun _ _ => True, fun _ _ => trivial, fun t _ _ => t = 0⟩
  refine ⟨h, ⟨1, ?_⟩, ?_⟩
  · intro t ht p hp q hq hn
    change t = 0 at hn
    omega
  · rintro ⟨p, _, hp⟩
    exact hp 0 p trivial rfl

#print axioms History.eventually_alive_iff_correct
#print axioms History.eventualWeakAccuracy_iff_correct_observers
#print axioms History.strongCompleteness_iff_common_cutoff
#print axioms History.eventualStrongAccuracy_iff_correct_processes

open DistributedAlgorithms.IOA.AsyncFailureDetectorConsensus

/-- Two half-population sets can be disjoint when the quorum test is weakened. -/
example : ∃ A B : Finset (Fin 4),
    4 ≤ 2 * A.card ∧ 4 ≤ 2 * B.card ∧ Disjoint A B :=
  ⟨{0, 1}, {2, 3}, by decide⟩

private def noCrashes : History 1 :=
  ⟨fun _ _ => True, fun _ _ => trivial, fun _ _ _ => False⟩

/-- A complete one-round history with an actual proposal, ACK, broadcast and
decision. A correct process can stop its round actions once it decides. -/
private def oneRound : Execution noCrashes (by decide) (fun _ => true) where
  sentP1 _ r v ts t := r = 1 ∧ v = true ∧ ts = 0 ∧ t = 1
  recvP1 _ _ r v ts t := r = 1 ∧ v = true ∧ ts = 0 ∧ t = 2
  proposed r v t := r = 1 ∧ v = true ∧ t = 3
  sentProp r _ v t := r = 1 ∧ v = true ∧ t = 3
  recvProp _ r v t := r = 1 ∧ v = true ∧ t = 4
  sentReply _ r b t := r = 1 ∧ b = true ∧ t = 5
  recvReply _ _ r b t := r = 1 ∧ b = true ∧ t = 6
  finished _ _ _ := False
  rbCast r v t := r = 1 ∧ v = true ∧ t = 7
  rbDeliver _ r v t := r = 1 ∧ v = true ∧ t = 8
  decided _ v t := v = true ∧ t = 8
  sentP1_spec := by rintro _ _ _ _ _ ⟨rfl, _, _, _⟩; exact ⟨le_rfl, trivial⟩
  sentP1_unique := by rintro _ _ _ _ _ _ _ _ ⟨_, rfl, rfl, rfl⟩ ⟨_, rfl, rfl, rfl⟩; simp
  sentP1_round_one := by rintro _ _ _ _ ⟨_, rfl, rfl, _⟩; simp
  sentP1_round_succ := by rintro _ r _ _ _ hr ⟨heq, _, _, _⟩; omega
  recvP1_origin := by
    rintro c _ _ _ _ _ ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨Subsingleton.elim c _, trivial, 1, by decide, rfl, rfl, rfl, rfl⟩
  proposed_spec := by
    rintro _ _ _ ⟨rfl, rfl, rfl⟩
    refine ⟨le_rfl, trivial, ⟨true, 0, 1, by decide, rfl, rfl, rfl, rfl⟩,
      {0}, fun _ => true, fun _ => 0, by decide, ?_, ?_⟩
    · exact fun _ _ => ⟨2, by decide, rfl, rfl, rfl, rfl⟩
    · exact ⟨0, by simp, rfl, fun _ _ => le_rfl⟩
  proposed_unique := by rintro _ _ _ _ _ ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩; simp
  sentProp_origin := by rintro _ _ _ _ ⟨rfl, rfl, rfl⟩; exact ⟨trivial, 3, le_rfl, rfl, rfl, rfl⟩
  recvProp_origin := by rintro _ _ _ _ ⟨rfl, rfl, rfl⟩; exact ⟨trivial, 3, by decide, rfl, rfl, rfl⟩
  sentReply_spec := by
    rintro _ _ _ _ ⟨rfl, rfl, rfl⟩
    exact ⟨le_rfl, trivial, ⟨true, 0, 1, by decide, rfl, rfl, rfl, rfl⟩,
      true, 4, by decide, rfl, rfl, rfl⟩
  sentReply_unique := by rintro _ _ _ _ _ _ ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩; simp
  recvReply_origin := by
    rintro c _ _ _ _ ⟨rfl, rfl, rfl⟩
    exact ⟨Subsingleton.elim c _, trivial, 5, by decide, rfl, rfl, rfl⟩
  finished_spec := by intro _ _ _ h; exact h.elim
  rbCast_spec := by
    rintro _ _ _ ⟨rfl, rfl, rfl⟩
    exact ⟨le_rfl, trivial, ⟨3, by decide, rfl, rfl, rfl⟩,
      ⟨true, 5, by decide, rfl, rfl, rfl⟩, {0}, by decide,
      fun _ _ => ⟨6, by decide, rfl, rfl, rfl⟩⟩
  finished_unique := by intro _ _ _ _ h; exact h.elim
  rbCast_unique := by rintro _ _ _ _ _ ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩; simp
  rb_integrity := by
    rintro _ _ _ _ ⟨rfl, rfl, rfl⟩
    exact ⟨trivial, le_rfl, 7, by decide, rfl, rfl, rfl⟩
  rbDeliver_unique := by rintro _ _ _ _ _ _ ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩; simp
  decided_spec := by rintro _ _ _ ⟨rfl, rfl⟩; exact ⟨trivial, 1, 8, le_rfl, rfl, rfl, rfl⟩
  decided_first := by rintro _ _ _ ⟨_, rfl⟩ _ _ ht ⟨_, rfl⟩; omega
  decided_same_time := by rintro _ _ _ _ ⟨rfl, _⟩ ⟨rfl, _⟩; rfl

private theorem oneRoundDecided (p : Fin 1) : oneRound.decided p true 8 :=
  ⟨rfl, rfl⟩

private theorem oneRoundFair : Fair oneRound where
  fair_start := by intro p _ h; exact (h true 8 (oneRoundDecided p)).elim
  fair_next_round := by intro p _ _ _ h; exact (h true 8 (oneRoundDecided p)).elim
  deliver_P1 := by rintro _ _ _ _ _ ⟨rfl, rfl, rfl, rfl⟩ _; exact ⟨2, by decide, rfl, rfl, rfl, rfl⟩
  fair_propose := by intro r _ _ _ _ _ h; exact (h true 8 (oneRoundDecided (coord (by decide) r))).elim
  fair_sendProp := by intro r _ _ _ _ h; exact (h true 8 (oneRoundDecided (coord (by decide) r))).elim
  deliver_Prop := by rintro _ _ _ _ ⟨rfl, rfl, rfl⟩ _; exact ⟨4, by decide, rfl, rfl, rfl⟩
  fair_reply_prop := by intro p _ _ _ _ _ _ _ h; exact (h true 8 (oneRoundDecided p)).elim
  fair_reply_suspect := by intro p _ _ _ _ _ h; exact (h true 8 (oneRoundDecided p)).elim
  deliver_Reply := by rintro _ _ _ _ ⟨rfl, rfl, rfl⟩ _; exact ⟨6, by decide, rfl, rfl, rfl⟩
  fair_noncoord_finish := by intro p _ _ _ _ h; exact (h true 8 (oneRoundDecided p)).elim
  fair_coord_phase4 := by intro r _ _ _ _ _ _ h; exact (h true 8 (oneRoundDecided (coord (by decide) r))).elim
  rb_validity := by rintro _ _ _ ⟨rfl, rfl, rfl⟩ _; exact ⟨8, by decide, rfl, rfl, rfl⟩
  rb_agreement := by intro _ _ r v t _ h _; exact ⟨t, h⟩
  fair_decide := by rintro p _ _ _ _ ⟨_, rfl, rfl⟩; exact Or.inr ⟨8, le_rfl, oneRoundDecided p⟩

example : ∀ p, noCrashes.Correct p → ∃ v t, oneRound.decided p v t := by
  apply oneRound.termination oneRoundFair
  · exact fun p hp => (hp (fun _ => trivial)).elim
  · exact ⟨0, fun _ => trivial, 0, fun _ _ _ _ hn => hn⟩
  · exact ⟨{0}, fun _ _ _ => trivial, by decide⟩


/-- A detector that suspects every process forever, with no actual crashes. -/
private def alwaysSuspect : History 2 :=
  ⟨fun _ _ => True, fun _ _ => trivial, fun _ _ _ => True⟩

/-- Both processes finish every round, all messages arrive, and every reply is
a NACK. This execution exercises the progress obligations without ever deciding. -/
private def allNacks : Execution alwaysSuspect (by decide) (fun _ => true) where
  sentP1 _ r v ts t := 1 ≤ r ∧ v = true ∧ ts = 0 ∧ t = 8 * r
  recvP1 c _ r v ts t := c = coord (by decide) r ∧ 1 ≤ r ∧
    v = true ∧ ts = 0 ∧ t = 8 * r + 1
  proposed r v t := 1 ≤ r ∧ v = true ∧ t = 8 * r + 2
  sentProp r _ v t := 1 ≤ r ∧ v = true ∧ t = 8 * r + 2
  recvProp _ r v t := 1 ≤ r ∧ v = true ∧ t = 8 * r + 4
  sentReply _ r b t := 1 ≤ r ∧ b = false ∧ t = 8 * r + 3
  recvReply c _ r b t := c = coord (by decide) r ∧ 1 ≤ r ∧
    b = false ∧ t = 8 * r + 5
  finished _ r t := 1 ≤ r ∧ t = 8 * r + 6
  rbCast _ _ _ := False
  rbDeliver _ _ _ _ := False
  decided _ _ _ := False
  sentP1_spec := by rintro _ _ _ _ _ ⟨hr, _, _, _⟩; exact ⟨hr, trivial⟩
  sentP1_unique := by rintro _ _ _ _ _ _ _ _ ⟨_, rfl, rfl, rfl⟩ ⟨_, rfl, rfl, rfl⟩; simp
  sentP1_round_one := by rintro _ _ _ _ ⟨_, rfl, rfl, _⟩; simp
  sentP1_round_succ := by
    intro p r v ts t hr hs
    obtain ⟨_, rfl, rfl, rfl⟩ := hs
    exact ⟨⟨8 * r + 6, by omega, hr, rfl⟩,
      true, 0, 8 * r, false, 8 * r + 3, ⟨hr, rfl, rfl, rfl⟩, ⟨hr, rfl, rfl⟩, rfl, rfl⟩
  recvP1_origin := by
    rintro c _ r _ _ _ ⟨hc, hr, rfl, rfl, rfl⟩
    exact ⟨hc, trivial, 8 * r, by omega, hr, rfl, rfl, rfl⟩
  proposed_spec := by
    rintro r _ _ ⟨hr, rfl, rfl⟩
    refine ⟨hr, trivial, ⟨true, 0, 8 * r, by omega, hr, rfl, rfl, rfl⟩,
      Finset.univ, fun _ => true, fun _ => 0, by decide, ?_, ?_⟩
    · exact fun _ _ => ⟨8 * r + 1, by omega, rfl, hr, rfl, rfl, rfl⟩
    · exact ⟨0, Finset.mem_univ _, rfl, fun _ _ => le_rfl⟩
  proposed_unique := by rintro _ _ _ _ _ ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩; simp
  sentProp_origin := by
    rintro r _ _ _ ⟨hr, rfl, rfl⟩
    exact ⟨trivial, 8 * r + 2, le_rfl, hr, rfl, rfl⟩
  recvProp_origin := by
    rintro _ r _ _ ⟨hr, rfl, rfl⟩
    exact ⟨trivial, 8 * r + 2, by omega, hr, rfl, rfl⟩
  sentReply_spec := by
    rintro _ r _ _ ⟨hr, rfl, rfl⟩
    exact ⟨hr, trivial, ⟨true, 0, 8 * r, by omega, hr, rfl, rfl, rfl⟩, trivial⟩
  sentReply_unique := by rintro _ _ _ _ _ _ ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩; simp
  recvReply_origin := by
    rintro c _ r _ _ ⟨hc, hr, rfl, rfl⟩
    exact ⟨hc, trivial, 8 * r + 3, by omega, hr, rfl, rfl⟩
  finished_spec := by
    rintro _ r _ ⟨hr, rfl⟩
    refine ⟨hr, trivial, ⟨false, 8 * r + 3, by omega, hr, rfl, rfl⟩,
      fun _ => Or.inl ⟨⟨true, 8 * r + 2, by omega, hr, rfl, rfl⟩,
        Finset.univ, by decide, ?_, ?_⟩⟩
    · exact fun _ _ => ⟨false, 8 * r + 5, by omega, rfl, hr, rfl, rfl⟩
    · exact ⟨0, Finset.mem_univ _, 8 * r + 5, by omega, rfl, hr, rfl, rfl⟩
  rbCast_spec := by intro _ _ _ h; exact h.elim
  finished_unique := by rintro _ _ _ _ ⟨_, rfl⟩ ⟨_, rfl⟩; rfl
  rbCast_unique := by intro _ _ _ _ _ h; exact h.elim
  rb_integrity := by intro _ _ _ _ h; exact h.elim
  rbDeliver_unique := by intro _ _ _ _ _ _ h; exact h.elim
  decided_spec := by intro _ _ _ h; exact h.elim
  decided_first := by intro _ _ _ h; exact h.elim
  decided_same_time := by intro _ _ _ _ h; exact h.elim

private theorem allNacksFair : Fair allNacks where
  fair_start := by intros; exact ⟨true, 0, 8, le_rfl, rfl, rfl, rfl⟩
  fair_next_round := by
    rintro _ r t _ _ hr ⟨_, rfl⟩
    exact ⟨true, 0, 8 * (r + 1), by omega, by omega, rfl, rfl, rfl⟩
  deliver_P1 := by
    rintro _ r _ _ _ ⟨hr, rfl, rfl, rfl⟩ _
    exact ⟨8 * r + 1, by omega, rfl, hr, rfl, rfl, rfl⟩
  fair_propose := by
    rintro r _ _ _ _ _ _ ⟨hr, _, _, _⟩ _ _
    exact ⟨true, 8 * r + 2, hr, rfl, rfl⟩
  fair_sendProp := by
    rintro r _ _ ⟨hr, rfl, rfl⟩ _ _ _
    exact ⟨8 * r + 2, le_rfl, hr, rfl, rfl⟩
  deliver_Prop := by
    rintro r _ _ _ ⟨hr, rfl, rfl⟩ _
    exact ⟨8 * r + 4, by omega, hr, rfl, rfl⟩
  fair_reply_prop := by
    rintro _ r _ _ _ _ _ _ _ ⟨hr, _, _, _⟩ _
    exact ⟨false, 8 * r + 3, hr, rfl, rfl⟩
  fair_reply_suspect := by
    rintro _ r _ _ _ _ _ _ ⟨hr, _, _, _⟩ _
    exact ⟨false, 8 * r + 3, hr, rfl, rfl⟩
  deliver_Reply := by
    rintro _ r _ _ ⟨hr, rfl, rfl⟩ _
    exact ⟨8 * r + 5, by omega, rfl, hr, rfl, rfl⟩
  fair_noncoord_finish := by
    rintro _ r _ _ _ _ _ ⟨hr, rfl, rfl⟩
    exact ⟨8 * r + 6, by omega, hr, rfl⟩
  fair_coord_phase4 := by
    rintro r _ _ _ _ _ _ _ ⟨hr, _, _⟩ _ _ _
    exact Or.inl ⟨8 * r + 6, hr, rfl⟩
  rb_validity := by intro _ _ _ h; exact h.elim
  rb_agreement := by intro _ _ _ _ _ _ h; exact h.elim
  fair_decide := by intro _ _ _ _ _ h; exact h.elim

/-- Without eventual weak accuracy, reliability, strong completeness and even
an entirely correct population permit an infinite undecided execution. -/
example : ∃ (h : History 2) (e : Execution h (by decide) (fun _ => true)),
    Fair e ∧ h.StrongCompleteness ∧ CorrectMajority h ∧ ¬ h.EventualWeakAccuracy ∧
      ∀ p r, 1 ≤ r → e.finished p r (8 * r + 6) ∧ e.Undecided p := by
  refine ⟨alwaysSuspect, allNacks, allNacksFair, ?_, ?_, ?_,
    fun _ _ hr => ⟨⟨hr, rfl⟩, fun _ _ h => h⟩⟩
  · exact fun p hp => (hp (fun _ => trivial)).elim
  · exact ⟨Finset.univ, fun _ _ _ => trivial, by decide⟩
  · rintro ⟨p, _, T, hT⟩
    exact hT T le_rfl p trivial trivial

#print axioms quorum_inter_nonempty
#print axioms Execution.sentP1_provenance
#print axioms Execution.locked_forces_proposals
#print axioms Execution.uniform_agreement
#print axioms Execution.uniform_validity
#print axioms Execution.one_shot_integrity
#print axioms Execution.all_correct_reach_round
#print axioms Execution.no_nack_in_accurate_round
#print axioms Execution.termination
#print axioms Execution.consensus_correctness
