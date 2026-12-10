import DistributedAlgorithms.IOA.AsyncGHSZeroIncomingSettledWave

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Extracts the base `.absorb` hop of any `SettledInitiateChain`: either the
chain is a single `.absorb` hop on `e`, or it has a first `.relay` service `b1`
at `W.target root` (`stage < sendAt0 < b1 < sendAt`) that relays
`(W.reverse root, .initiate l f .settled)` onto a second `Branch` port
`e1 ≠ W.reverse root`. -/
theorem settled_initiate_chain_base_hop
    (run : r.IsExecution (network W.toLinks))
    {l f e sendAt} (chain : SettledInitiateChain W.toLinks r l f e sendAt) :
    (∃ stage t, stage < sendAt ∧ Nonempty (SettledAbsorption W.toLinks r e stage l f) ∧
      r.events.get? sendAt = some (.send e (.initiate l f .settled), t)) ∨
    (∃ root stage sendAt0 b1 e1 u1 tail1,
      stage < sendAt0 ∧ sendAt0 < b1 ∧ b1 < sendAt ∧
      e1 ≠ W.reverse root ∧
      HasBranch (r.stateAt b1) (W.target root) e1 ∧
      Nonempty (SettledAbsorption W.toLinks r root stage l f) ∧
      r.events.get? b1 = some (.internal (W.target root) (), u1) ∧
      (r.stateAt b1 (.inl (W.target root))).inbox = (W.reverse root, .initiate l f .settled) :: tail1) := by
  induction chain with
  | @absorb e n b t earlier source sent =>
    exact Or.inl ⟨b, t, earlier, ⟨source⟩, sent⟩
  | @relay e p n b d k tail u v t prev beforeRecv beforeServ beforeSend diff br _ serv head _ ih =>
    rcases ih with ⟨stage, _, hsb, ⟨src⟩, _⟩ |
      ⟨root, stage, sendAt0, b1, e1, u1, tail1, h1, h2, h3, hne, hbr, hsrc, ev1, hd1⟩
    · right
      obtain ⟨_, _, _, _, hLbl, _⟩ := inbox_head_occurrence_has_delivery W.toLinks run head
      obtain ⟨_, _, hTgt⟩ := (inbox_occurrence_label_is_delivery W.toLinks (hLbl ▸ List.mem_cons_self ..)).2
      have hSrcE : W.source e = W.target (W.reverse p) := hTgt.symm
      refine ⟨W.reverse p, stage, k, b, e, u, tail, hsb,
        Nat.lt_trans beforeRecv beforeServ, beforeSend,
        by simpa only [W.reverse_reverse] using diff,
        ?_, ⟨src⟩, ?_, ?_⟩
      · rw [← hSrcE]; exact br
      · rw [← hSrcE]; exact serv
      · rw [← hSrcE, W.reverse_reverse]; exact head
    · exact Or.inr ⟨root, stage, sendAt0, b1, e1, u1, tail1, h1, h2,
        Nat.lt_trans h3 (Nat.lt_trans beforeRecv (Nat.lt_trans beforeServ beforeSend)),
        hne, hbr, hsrc, ev1, hd1⟩

/-- If a non-quiet process `i` (`testing ≠ none ∨ 0 < reportsDue`) services
`(p, .initiate l f .settled)` at step `a` under `InitiatesUseCompletedLinks W r a`
and `onePort`, and the base `SettledAbsorption` `abs` of its `SettledInitiateChain`
has `abs.incomingLevel = 0`, then `W.source root` MUST have sent TWO strictly
ordered physical `Initiate` packets `k0 < k1 < a` on `root` itself: an earlier
`Initiate` serviced at `m < obs ≤ a` while `W.target root` was still coreless,
followed by `(root, .initiate l f .settled)` serviced at `obs` on `W.reverse root`. -/
theorem nonquiet_zero_incoming_settled_chain_has_two_root_initiates
    (run : r.IsExecution (network W.toLinks))
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a i p l f u tail sendAt}
    (ev : r.events.get? a = some (.internal i (), u))
    (head : (r.stateAt a (.inl i)).inbox = (p, .initiate l f .settled) :: tail)
    (hpSrc : W.source p = i)
    (hSendLt : sendAt < a)
    (chain : SettledInitiateChain W.toLinks r l f (W.reverse p) sendAt)
    (linked : InitiatesUseCompletedLinks W r a)
    (nonQuiet : (r.stateAt a (.inl i)).testing ≠ none ∨ 0 < (r.stateAt a (.inl i)).reportsDue) :
    ∃ root stage, ∃ abs : SettledAbsorption W.toLinks r root stage l f,
      stage < a ∧
      (abs.incomingLevel = 0 →
        ∃ obs m k0 k1 l' f' mode' v0 v1,
          abs.connectSend ≤ m ∧ m < obs ∧ obs ≤ a ∧
          k0 < k1 ∧ k1 < obs ∧
          (r.stateAt m (.inl (W.target root))).core = none ∧
          r.events.get? k0 = some (.send root (.initiate l' f' mode'), v0) ∧
          r.events.get? k1 = some (.send root (.initiate l f .settled), v1)) := by
  rcases settled_initiate_chain_base_hop run chain with
    ⟨stage, _, hStageLt, ⟨abs⟩, _⟩ |
    ⟨root, stage, sendAt0, b1, e1, u1, tail1, hStage0, h0b1, hb1s, hne1, hbr1, ⟨abs⟩, ev1, head1⟩
  · -- Direct `.absorb` hop: `root = W.reverse p`, `W.target root = i`, `obs = a`.
    refine ⟨W.reverse p, stage, abs, Nat.lt_trans hStageLt hSendLt, fun hZero => ?_⟩
    have hTgtEq : W.target (W.reverse p) = i := by rw [W.target_reverse, hpSrc]
    have hCoreNe : (r.stateAt a (.inl (W.target (W.reverse p)))).core ≠ none := by
      rw [hTgtEq]
      intro hCore
      have hQ := coreless_quiet_at run a i hCore
      rcases nonQuiet with ht | hd
      · exact ht hQ.1
      · omega
    have hck : abs.connectSend ≤ a :=
      Nat.le_of_lt (Nat.lt_trans abs.earlier (Nat.lt_trans hStageLt hSendLt))
    obtain ⟨m, _, _, l', f', mode', uM, _, tailM, hcm, hma, _, _, hCoreM, _, evM, headM⟩ :=
      zero_incoming_settled_absorption_target_needs_earlier_root_initiate
        run onePort abs hZero hck linked (Or.inl hCoreNe)
    have hSrcRev : W.source (W.reverse (W.reverse p)) = W.target (W.reverse p) :=
      W.source_reverse (W.reverse p)
    have evM' : r.events.get? m = some (.internal (W.source (W.reverse (W.reverse p))) (), uM) := by
      rw [hSrcRev]; exact evM
    have headM' : (r.stateAt m (.inl (W.source (W.reverse (W.reverse p))))).inbox =
        (W.reverse (W.reverse p), .initiate l' f' mode') :: tailM := by
      rw [hSrcRev]; exact headM
    have evA' : r.events.get? a = some (.internal (W.source (W.reverse (W.reverse p))) (), u) := by
      rw [hSrcRev, hTgtEq]; exact ev
    have headA' : (r.stateAt a (.inl (W.source (W.reverse (W.reverse p))))).inbox =
        (W.reverse (W.reverse p), .initiate l f .settled) :: tail := by
      rw [hSrcRev, hTgtEq, W.reverse_reverse]; exact head
    obtain ⟨d0, hd0m, d1, hd1a, _, _, _, _, _, k0, hk0d0, k1, hk1d1, hk01, v0, v1, hSent0, hSent1⟩ :=
      ordered_initiate_services_have_ordered_sends run hma evM' evA' headM' headA'
    rw [W.reverse_reverse] at hSent0 hSent1
    exact ⟨a, m, k0, k1, l', f', mode', v0, v1, hcm, hma, le_rfl, hk01,
      Nat.lt_trans hk1d1 hd1a, hCoreM, hSent0, hSent1⟩
  · -- First `.relay` hop at `b1 < sendAt < a`: `W.target root` has second Branch port `e1 ≠ W.reverse root`.
    have hb1LtA : b1 < a := Nat.lt_trans hb1s hSendLt
    refine ⟨root, stage, abs, Nat.lt_trans hStage0 (Nat.lt_trans h0b1 hb1LtA), fun hZero => ?_⟩
    have hck : abs.connectSend ≤ b1 :=
      Nat.le_of_lt (Nat.lt_trans abs.earlier (Nat.lt_trans hStage0 h0b1))
    have hLinkedB1 : InitiatesUseCompletedLinks W r b1 :=
      fun x hx => linked x (Nat.lt_trans hx hb1LtA)
    obtain ⟨m, _, _, l', f', mode', uM, _, tailM, hcm, hmb1, _, _, hCoreM, _, evM, headM⟩ :=
      zero_incoming_settled_absorption_target_needs_earlier_root_initiate
        run onePort abs hZero hck hLinkedB1 (Or.inr ⟨e1, hne1, hbr1⟩)
    have hSrcRev : W.source (W.reverse root) = W.target root := W.source_reverse root
    have evM' : r.events.get? m = some (.internal (W.source (W.reverse root)) (), uM) := by
      rw [hSrcRev]; exact evM
    have headM' : (r.stateAt m (.inl (W.source (W.reverse root)))).inbox =
        (W.reverse root, .initiate l' f' mode') :: tailM := by
      rw [hSrcRev]; exact headM
    have ev1' : r.events.get? b1 = some (.internal (W.source (W.reverse root)) (), u1) := by
      rw [hSrcRev]; exact ev1
    have head1' : (r.stateAt b1 (.inl (W.source (W.reverse root)))).inbox =
        (W.reverse root, .initiate l f .settled) :: tail1 := by
      rw [hSrcRev]; exact head1
    obtain ⟨d0, hd0m, d1, hd1b, _, _, _, _, _, k0, hk0d0, k1, hk1d1, hk01, v0, v1, hSent0, hSent1⟩ :=
      ordered_initiate_services_have_ordered_sends run hmb1 evM' ev1' headM' head1'
    rw [W.reverse_reverse] at hSent0 hSent1
    exact ⟨b1, m, k0, k1, l', f', mode', v0, v1, hcm, hmb1, Nat.le_of_lt hb1LtA, hk01,
      Nat.lt_trans hk1d1 hd1b, hCoreM, hSent0, hSent1⟩

end DistributedAlgorithms.GHS.Protocol

