import DistributedAlgorithms.IOA.AsyncGHSLevelBound

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

private theorem mono_bounded_eventually_constant {f : Nat → Nat} {B : Nat}
    (mono : ∀ {a b}, a ≤ b → f a ≤ f b) (bound : ∀ n, f n ≤ B) :
    ∃ stab, ∀ k ≥ stab, f k = f stab := by
  have aux : ∀ d n, B - f n ≤ d → ∃ stab ≥ n, ∀ k ≥ stab, f k = f stab := by
    intro d
    induction d with
    | zero =>
      intro n h0
      refine ⟨n, le_rfl, fun k hk => ?_⟩
      have h1 := mono hk
      have h2 := bound k
      omega
    | succ d ih =>
      intro n hd
      by_cases hconst : ∀ k ≥ n, f k = f n
      · exact ⟨n, le_rfl, hconst⟩
      · push Not at hconst
        obtain ⟨k, nk, hne⟩ := hconst
        have hlt : f n < f k := lt_of_le_of_ne (mono nk) hne.symm
        obtain ⟨stab, ks, hstab⟩ := ih k (by omega)
        exact ⟨stab, nk.trans ks, hstab⟩
  obtain ⟨stab, _, hstab⟩ := aux B 0 (Nat.sub_le B (f 0))
  exact ⟨stab, hstab⟩

/-- On any finite graph where every prefix `BranchGraph` is acyclic, both the
logical ranks `completedLevels W r k` and the `CompletedJoinGraph W r k`
eventually stabilize permanently at some step `stab`. -/
theorem completed_levels_and_graph_eventually_stabilize [Fintype Node]
    (run : r.IsExecution (network W.toLinks))
    (forest : ∀ k, (BranchGraph W (r.stateAt k)).IsAcyclic) :
    ∃ stab, ∀ k ≥ stab,
      (∀ x, completedLevels W r k x = completedLevels W r stab x) ∧
      CompletedJoinGraph W r k = CompletedJoinGraph W r stab := by
  classical
  let totalRank (n : Nat) : Nat := Finset.univ.sum (fun x : Node => completedLevels W r n x)
  have rankMono : ∀ {a b}, a ≤ b → totalRank a ≤ totalRank b := fun ab =>
    Finset.sum_le_sum fun x _ => completedLevels_mono W ab x
  have rankBound : ∀ n, totalRank n ≤ Fintype.card Node * Nat.log 2 (Fintype.card Node) := fun n => by
    calc totalRank n
        ≤ Finset.univ.sum (fun _ : Node => Nat.log 2 (Fintype.card Node)) :=
          Finset.sum_le_sum fun x _ => completedLevels_le_log2_card run n (forest n) x
      _ = Fintype.card Node * Nat.log 2 (Fintype.card Node) := by
          simp [Finset.sum_const, Finset.card_univ]
  obtain ⟨stabL, hstabL⟩ := mono_bounded_eventually_constant rankMono rankBound
  let edgeCount (n : Nat) : Nat :=
    (Finset.univ.filter fun p : Node × Node => (CompletedJoinGraph W r n).Adj p.1 p.2).card
  have edgeMono : ∀ {a b}, a ≤ b → edgeCount a ≤ edgeCount b := fun ab =>
    Finset.card_le_card fun p hp => by
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨hp.1, completed_join_graph_mono W ab hp.2⟩
  have edgeBound : ∀ n, edgeCount n ≤ Fintype.card (Node × Node) := fun n =>
    (Finset.card_filter_le _ _).trans (by simp)
  obtain ⟨stabG, hstabG⟩ := mono_bounded_eventually_constant edgeMono edgeBound
  refine ⟨max stabL stabG, fun k hk => ?_⟩
  have hkL : stabL ≤ k := (le_max_left ..).trans hk
  have hkG : stabG ≤ k := (le_max_right ..).trans hk
  constructor
  · intro x
    have sumEq : totalRank k = totalRank (max stabL stabG) :=
      (hstabL k hkL).trans (hstabL (max stabL stabG) (le_max_left ..)).symm
    by_contra hne
    have hlt : completedLevels W r (max stabL stabG) x < completedLevels W r k x :=
      lt_of_le_of_ne (completedLevels_mono W hk x) (Ne.symm hne)
    have hsumLt : totalRank (max stabL stabG) < totalRank k :=
      Finset.sum_lt_sum (fun y _ => completedLevels_mono W hk y) ⟨x, Finset.mem_univ x, hlt⟩
    omega
  · ext u v
    constructor
    · intro hadj
      have hsub : (Finset.univ.filter fun p : Node × Node =>
            (CompletedJoinGraph W r (max stabL stabG)).Adj p.1 p.2) ⊆
          (Finset.univ.filter fun p : Node × Node =>
            (CompletedJoinGraph W r k).Adj p.1 p.2) := fun p hp => by
        rw [Finset.mem_filter] at hp ⊢
        exact ⟨hp.1, completed_join_graph_mono W hk hp.2⟩
      have hcardEq : edgeCount (max stabL stabG) = edgeCount k :=
        (hstabG (max stabL stabG) (le_max_right ..)).trans (hstabG k hkG).symm
      have hsetEq := Finset.eq_of_subset_of_card_le hsub hcardEq.ge
      have hmem : (u, v) ∈ Finset.univ.filter (fun p : Node × Node =>
          (CompletedJoinGraph W r (max stabL stabG)).Adj p.1 p.2) := by
        rw [hsetEq, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hadj⟩
      exact (Finset.mem_filter.mp hmem).2
    · exact fun hadj => completed_join_graph_mono W hk hadj

/-- Under acyclic branch forests, `BoundaryCertificate.upper`, and monotone
non-decreasing installed levels (`noDrop`), every process's installed `level`
eventually stabilizes permanently at some step `stab`. -/
theorem installed_levels_eventually_stabilize [Fintype Node]
    (run : r.IsExecution (network W.toLinks))
    (forest : ∀ k, (BranchGraph W (r.stateAt k)).IsAcyclic)
    (upper : ∀ k x, (r.stateAt k (.inl x)).level ≤ completedLevels W r k x)
    (noDrop : ∀ k x, (r.stateAt k (.inl x)).level ≤ (r.stateAt (k + 1) (.inl x)).level) :
    ∃ stab, ∀ k ≥ stab, ∀ x,
      (r.stateAt k (.inl x)).level = (r.stateAt stab (.inl x)).level := by
  have levMono : ∀ {a b}, a ≤ b → ∀ x,
      (r.stateAt a (.inl x)).level ≤ (r.stateAt b (.inl x)).level := by
    intro a b ab x
    induction b, ab using Nat.le_induction with
    | base => exact le_rfl
    | succ m _ ih => exact ih.trans (noDrop m x)
  let totalLev (n : Nat) : Nat := Finset.univ.sum (fun x : Node => (r.stateAt n (.inl x)).level)
  have totalMono : ∀ {a b}, a ≤ b → totalLev a ≤ totalLev b := fun ab =>
    Finset.sum_le_sum fun x _ => levMono ab x
  have totalBound : ∀ n, totalLev n ≤ Fintype.card Node * Nat.log 2 (Fintype.card Node) := fun n => by
    calc totalLev n
        ≤ Finset.univ.sum (fun _ : Node => Nat.log 2 (Fintype.card Node)) :=
          Finset.sum_le_sum fun x _ =>
            (upper n x).trans (completedLevels_le_log2_card run n (forest n) x)
      _ = Fintype.card Node * Nat.log 2 (Fintype.card Node) := by
          simp [Finset.sum_const, Finset.card_univ]
  obtain ⟨stab, hstab⟩ := mono_bounded_eventually_constant totalMono totalBound
  refine ⟨stab, fun k hk x => ?_⟩
  by_contra hne
  have hlt : (r.stateAt stab (.inl x)).level < (r.stateAt k (.inl x)).level :=
    lt_of_le_of_ne (levMono hk x) (Ne.symm hne)
  have hsumLt : totalLev stab < totalLev k :=
    Finset.sum_lt_sum (fun y _ => levMono hk y) ⟨x, Finset.mem_univ x, hlt⟩
  have hsumEq := hstab k hk
  omega


end DistributedAlgorithms.GHS.Protocol

