import DistributedAlgorithms.IOA.AsyncGHSOneChangeRootReduction
import DistributedAlgorithms.IOA.AsyncGHSChangeRootFinite

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Two winning-parent `Report` triggers at `i` (`j1 < j2`) separated by
`NoInstallation r i (j1 + 1) j2` must arrive on the same parent port `p1` from
two distinct physical `Report` sends `a1 ≠ a2` by `G.target p1`. Under
`ProbeMessageInvariant` and `CountedDebitOrigin` before `j2`,
`no_second_report_without_installation` forces an intervening `Initiate`
installation at `G.target p1` strictly between `min a1 a2` and `max a1 a2`. -/
theorem double_winning_parent_report_triggers_require_peer_installation
    (run : r.IsExecution (network G)) {i j1 j2 u1 p1 v1 tail1 u2 p2 v2 tail2}
    (h12 : j1 < j2)
    (noInst : NoInstallation r i (j1 + 1) j2)
    (ev1 : r.events.get? j1 = some (.internal i (), u1))
    (head1 : (r.stateAt j1 (.inl i)).inbox = (p1, .report v1) :: tail1)
    (par1 : (r.stateAt j1 (.inl i)).parent = some p1)
    (ns1 : (r.stateAt j1 (.inl i)).phase ≠ .searching)
    (imp1 : improves (r.stateAt j1 (.inl i)).bestWeight v1 = true)
    (ev2 : r.events.get? j2 = some (.internal i (), u2))
    (head2 : (r.stateAt j2 (.inl i)).inbox = (p2, .report v2) :: tail2)
    (par2 : (r.stateAt j2 (.inl i)).parent = some p2)
    (ns2 : (r.stateAt j2 (.inl i)).phase ≠ .searching)
    (imp2 : improves (r.stateAt j2 (.inl i)).bestWeight v2 = true)
    (counts : ∀ k < j2, ProbeMessageInvariant G (r.stateAt k))
    (origins : ∀ actor k, k < j2 → ChildReportDebit r actor k →
      Nonempty (CountedDebitOrigin G r actor k)) :
    p2 = p1 ∧
    ∃ s1 s2, s1 < s2 ∧ s2 < j2 ∧
      ¬ NoInstallation r (G.target p1) (s1 + 1) s2 := by
  have hParPost1 : (r.stateAt (j1 + 1) (.inl i)).parent = some p1 := by
    have post1 : r.stateAt (j1 + 1) = u1 := by simp only [Path.stateAt, ev1]
    rw [post1, service_head_effect run.2 ev1 head1]
    unfold dispatch receiveReport
    dsimp only
    rw [par1, ite_eq_right (by simp), ite_eq_right ns1, ite_eq_left imp1]
    unfold followBest
    split
    · rfl
    · split <;> rfl
  have hParEq : (r.stateAt j2 (.inl i)).parent = some p1 := by
    have hMeta := (metadata_preserved_without_installation run (Nat.succ_le_of_lt h12)
      (fun k hlo hhi t p l f mode tail ev head => noInst k hlo hhi t p l f mode tail ev head)).2.2
    rw [hMeta, hParPost1]
  have hp21 : p2 = p1 := Option.some.inj (par2.symm.trans hParEq)
  rcases hp21 with rfl
  have trig1 : ChangeRootTrigger (r.stateAt j1 (.inl i)) p2 (.report v1) :=
    Or.inr ⟨v1, rfl, par1, ns1, imp1⟩
  have trig2 : ChangeRootTrigger (r.stateAt j2 (.inl i)) p2 (.report v2) :=
    Or.inr ⟨v2, rfl, par2, ns2, imp2⟩
  obtain ⟨orig1, hwire1, hpkt1, _⟩ := routing_input_origin run ev1 head1 trig1
  obtain ⟨orig2, hwire2, hpkt2, _⟩ := routing_input_origin run ev2 head2 trig2
  have hne : orig1.sentAt ≠ orig2.sentAt := by
    intro hEq
    have hjEq := orig1.same_send_same_service orig2 hEq
    omega
  have hlt1 : orig1.sentAt < j1 := by
    obtain ⟨a', ha'Lt, _, _, hord'⟩ := receive_has_wire_occurrence run orig1.received
    have hEq := wire_occurrence_send_unique orig1.sent (by assumption) orig1.ordinal hord'
    exact (hEq ▸ ha'Lt).trans
      (inbox_occurrence_label_is_delivery G (orig1.head ▸ List.mem_cons_self ..)).1
  have hlt2 : orig2.sentAt < j2 := by
    obtain ⟨a', ha'Lt, _, _, hord'⟩ := receive_has_wire_occurrence run orig2.received
    have hEq := wire_occurrence_send_unique orig2.sent (by assumption) orig2.ordinal hord'
    exact (hEq ▸ ha'Lt).trans
      (inbox_occurrence_label_is_delivery G (orig2.head ▸ List.mem_cons_self ..)).1
  have hSent1 : r.events.get? orig1.sentAt = some (.send (G.reverse p2) (.report v1), orig1.sendState) := by
    simpa only [hwire1, hpkt1] using orig1.sent
  have hSent2 : r.events.get? orig2.sentAt = some (.send (G.reverse p2) (.report v2), orig2.sendState) := by
    simpa only [hwire2, hpkt2] using orig2.sent
  refine ⟨rfl, ?_⟩
  rcases lt_or_gt_of_ne hne with h1lt2 | h2lt1
  · refine ⟨orig1.sentAt, orig2.sentAt, h1lt2, hlt2, fun hNoInst => ?_⟩
    have hSrc : G.source (G.reverse p2) = G.target p2 := G.source_reverse p2
    exact no_second_report_without_installation run hSent1 hSent2 rfl h1lt2
      (hSrc ▸ hNoInst)
      (fun k hk => counts k (Nat.lt_trans hk hlt2))
      (fun actor k hk deb => origins actor k (Nat.lt_trans hk hlt2) deb)
  · refine ⟨orig2.sentAt, orig1.sentAt, h2lt1, Nat.lt_trans hlt1 h12, fun hNoInst => ?_⟩
    have hSrc : G.source (G.reverse p2) = G.target p2 := G.source_reverse p2
    exact no_second_report_without_installation run hSent2 hSent1 rfl h2lt1
      (hSrc ▸ hNoInst)
      (fun k hk => counts k (Nat.lt_trans hk (Nat.lt_trans hlt1 h12)))
      (fun actor k hk deb => origins actor k (Nat.lt_trans hk (Nat.lt_trans hlt1 h12)) deb)

/-- Sharpens `oneChangeRootPerLevel_or_same_level_reinstall_or_double_trigger`
: under `noDrop`, `ProbeMessageInvariant`, and `CountedDebitOrigin`,
either `oneChangeRootPerLevel` holds globally, or some node `i` has two
`.changeRoot` sends at the same level `L` with one of three sharp witnesses:
1. an intervening same-level `Initiate` reinstallation at `i` in `(j1, j2)`,
2. two winning-parent `Report` triggers in the same epoch forcing an intervening
   `Initiate` installation at `G.target p1` strictly before `j2`, or
3. a same-epoch double trigger (`NoInstallation r i (j1 + 1) j2`) in which at
   least one of `j1` or `j2` services an incoming `.changeRoot` packet at `i`. -/
theorem oneChangeRootPerLevel_or_reinstall_or_peer_install_or_changeRoot_arrival
    (run : r.IsExecution (network G))
    (noDrop : ∀ k x, (r.stateAt k (.inl x)).level ≤ (r.stateAt (k + 1) (.inl x)).level)
    (counts : ∀ k, ProbeMessageInvariant G (r.stateAt k))
    (origins : ∀ actor k, ChildReportDebit r actor k →
      Nonempty (CountedDebitOrigin G r actor k)) :
    (∀ a b, a < b → ∀ p q t u,
      G.source p = G.source q →
      r.events.get? a = some (.send p .changeRoot, t) →
      r.events.get? b = some (.send q .changeRoot, u) →
      (r.stateAt a (.inl (G.source p))).level < (r.stateAt b (.inl (G.source q))).level) ∨
    (∃ i L a b p q j1 j2,
      j1 < a ∧ a < j2 ∧ j2 < b ∧
      G.source p = i ∧ G.source q = i ∧
      (∀ k, j1 ≤ k → k ≤ b → (r.stateAt k (.inl i)).level = L) ∧
      ((∃ inst r_in f mode u_in tail_in,
          j1 < inst ∧ inst < j2 ∧
          r.events.get? inst = some (.internal i (), u_in) ∧
          (r.stateAt inst (.inl i)).inbox = (r_in, .initiate L f mode) :: tail_in) ∨
       (NoInstallation r i (j1 + 1) j2 ∧
        ∃ p1 s1 s2, s1 < s2 ∧ s2 < j2 ∧
          (r.stateAt j1 (.inl i)).parent = some p1 ∧
          ¬ NoInstallation r (G.target p1) (s1 + 1) s2) ∨
       (NoInstallation r i (j1 + 1) j2 ∧
        ((∃ u1 p1 tail1,
            r.events.get? j1 = some (.internal i (), u1) ∧
            (r.stateAt j1 (.inl i)).inbox = (p1, .changeRoot) :: tail1) ∨
         (∃ u2 p2 tail2,
            r.events.get? j2 = some (.internal i (), u2) ∧
            (r.stateAt j2 (.inl i)).inbox = (p2, .changeRoot) :: tail2))))) := by
  rcases oneChangeRootPerLevel_or_same_level_reinstall_or_double_trigger run noDrop with
    hOne | ⟨i, L, a, b, p, q, j1, j2, hj1a, haj2, hj2b, hp, hq, hConst, hRest⟩
  · exact Or.inl hOne
  · right
    refine ⟨i, L, a, b, p, q, j1, j2, hj1a, haj2, hj2b, hp, hq, hConst, ?_⟩
    rcases hRest with hInst | ⟨hNoInst, ⟨u1, p1, m1, tail1, ev1, head1, trig1⟩,
        ⟨u2, p2, m2, tail2, ev2, head2, trig2⟩⟩
    · exact Or.inl hInst
    · rcases trig1 with rfl | ⟨v1, rfl, par1, ns1, imp1⟩
      · exact Or.inr (Or.inr ⟨hNoInst, Or.inl ⟨u1, p1, tail1, ev1, head1⟩⟩)
      · rcases trig2 with rfl | ⟨v2, rfl, par2, ns2, imp2⟩
        · exact Or.inr (Or.inr ⟨hNoInst, Or.inr ⟨u2, p2, tail2, ev2, head2⟩⟩)
        · obtain ⟨_, s1, s2, hs12, hs2j2, hPeerInst⟩ :=
            double_winning_parent_report_triggers_require_peer_installation
              run (Nat.lt_trans hj1a haj2) hNoInst ev1 head1 par1 ns1 imp1
              ev2 head2 par2 ns2 imp2
              (fun k _ => counts k) (fun actor k _ deb => origins actor k deb)
          exact Or.inr (Or.inl ⟨hNoInst, p1, s1, s2, hs12, hs2j2, par1, hPeerInst⟩)

end DistributedAlgorithms.GHS.Protocol

