import DistributedAlgorithms.IOA.AsyncHybridBFSEpochPortBounds
import DistributedAlgorithms.IOA.AsyncHybridBFSEpochLifecycle
import DistributedAlgorithms.IOA.AsyncHybridBFSEpochTermination
import DistributedAlgorithms.IOA.AsyncHybridBFSEpochTerminalCost

namespace DistributedAlgorithms.HybridBFS.Epochs

open IOA
open AsyncSpanningTree (Wiring)
open LayeredBFS (frontier)
open AsyncBellmanFord (HopWalk)
open scoped NNReal

/-!
# §15.4 Hybrid BFS Parallel Per-Epoch Critical-Path Timing

This module sharpens the §15.4 Hybrid BFS multi-epoch timing bound from the
conservative sequential event-counting bound (`R * O(E * w) * δ`) to the
**parallel per-epoch critical-path bound**, completely independent of `|E|`:

1. **Phase 1 (Root `.begin` + Old-tree wake wave)**: `ell + H_old * (ell + wireD)`
   (using the `≤ 1` per-port `.work` bound for internal old-tree nodes `d < b.base`).
2. **Phase 2 (Width-`w` frontier search wave)**: `w * ((2w + 1) * ell + wireD)`,
   after which every node at distance `≤ b.base + w` has its final distance and
   no further `.work` frames can be generated.
3. **Phase 3 (Global `.work` buffer & wire drain)**: `(2w + 1) * ell + wireD`.
4. **Phase 4 (Non-release `.ack` drain + `holdsCreditFor` DAG convergecast + root `.close` + root `.advance`/`.finish`)**:
   `((2w + 1) * ell + wireD) + N * ((2w + 2) * ell + wireD) + 2 * ell`.

Composing across `R = (H + w - 1) / w + 1` epochs with
`terminal_all_reachable_output_within_parallel_bound` (`H * (ell + wireD) + ell`)
and deriving `WireDeliveryCap r time ((4 * w + 2) * d_wire)` from concrete FIFO
delivery task caps `d_wire` yields an end-to-end, `|E|`-independent parallel
elapsed-time theorem.
-/

/-- Parallel per-epoch elapsed-time upper bound for a single Hybrid BFS epoch
(from epoch start through root `.close` and `.advance`/`.finish`), completely
independent of the number of edges `|E|`. -/
def epochParallelBound (H_old width N : Nat) (ell wireD : ℝ≥0) : ℝ≥0 :=
  (ell + (H_old : ℝ≥0) * (ell + wireD)) +
  (width : ℝ≥0) * (((2 * width + 1 : Nat) : ℝ≥0) * ell + wireD) +
  (((2 * width + 1 : Nat) : ℝ≥0) * ell + wireD) +
  (((2 * width + 1 : Nat) : ℝ≥0) * ell + wireD) +
  (N : ℝ≥0) * (((2 * width + 2 : Nat) : ℝ≥0) * ell + wireD) +
  2 * ell

lemma epochParallelBound_mono_H {H1 H2 width N : Nat} (hLe : H1 ≤ H2) (ell wireD : ℝ≥0) :
    epochParallelBound H1 width N ell wireD ≤ epochParallelBound H2 width N ell wireD := by
  unfold epochParallelBound
  gcongr

section ByCutoffCombinators

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]

/-- Either the epoch window already reached `first + length` by time `T`,
or predicate `P` holds at some offset `m ≤ length` with `time (first + m) ≤ T`. -/
def ByCutoff (time : Nat → ℝ≥0) (first length : Nat) (T : ℝ≥0) (P : Nat → Prop) : Prop :=
  time (first + length) ≤ T ∨ ∃ m ≤ length, time (first + m) ≤ T ∧ P m

private lemma byCutoff_mono_time {time : Nat → ℝ≥0} {first length : Nat} {T1 T2 : ℝ≥0}
    {P : Nat → Prop} (hT : T1 ≤ T2) (h : ByCutoff time first length T1 P) :
    ByCutoff time first length T2 P := by
  rcases h with hEnd | ⟨m, hm, hTm, hP⟩
  · exact Or.inl (hEnd.trans hT)
  · exact Or.inr ⟨m, hm, hTm.trans hT, hP⟩

private lemma byCutoff_imp {time : Nat → ℝ≥0} {first length : Nat} {T : ℝ≥0}
    {P Q : Nat → Prop} (hImp : ∀ m ≤ length, P m → Q m)
    (h : ByCutoff time first length T P) :
    ByCutoff time first length T Q := by
  rcases h with hEnd | ⟨m, hm, hTm, hP⟩
  · exact Or.inl hEnd
  · exact Or.inr ⟨m, hm, hTm, hImp m hm hP⟩

/-- Combine finitely many monotone `ByCutoff` properties at a single shared
index `m ≤ length` with `time (first + m) ≤ T`. -/
private lemma byCutoff_forall_monotone {α : Type} [Fintype α]
    {time : Nat → ℝ≥0} {first length : Nat} {T : ℝ≥0}
    (hBase : time first ≤ T)
    (P : α → Nat → Prop)
    (hMono : ∀ a m1 m2, m1 ≤ m2 → m2 ≤ length → P a m1 → P a m2)
    (hAll : ∀ a, ByCutoff time first length T (P a)) :
    ByCutoff time first length T (fun m => ∀ a, P a m) := by
  classical
  by_cases hEnd : time (first + length) ≤ T
  · exact Or.inl hEnd
  · have hEach : ∀ a, ∃ m ≤ length, time (first + m) ≤ T ∧ P a m := by
      intro a
      rcases hAll a with hE | hW
      · exact (hEnd hE).elim
      · exact hW
    choose idx hIdxLe hIdxTime hIdxP using hEach
    let mMax : Nat := Finset.univ.sup idx
    have hmMaxLe : mMax ≤ length := by
      exact Finset.sup_le (fun a _ => hIdxLe a)
    have hmMaxTime : time (first + mMax) ≤ T := by
      by_cases hEmpty : (Finset.univ : Finset α).Nonempty
      · obtain ⟨a0, _, hEq⟩ := Finset.exists_mem_eq_sup Finset.univ hEmpty idx
        rw [show mMax = idx a0 from hEq]
        exact hIdxTime a0
      · have hEmp : (Finset.univ : Finset α) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hEmpty
        have hZero : mMax = 0 := by simp [mMax, hEmp]
        rw [hZero, Nat.add_zero]
        exact hBase
    refine Or.inr ⟨mMax, hmMaxLe, hmMaxTime, fun a => ?_⟩
    exact hMono a (idx a) mMax (Finset.le_sup (f := idx) (Finset.mem_univ a)) hmMaxLe (hIdxP a)

/-- Variant of `byCutoff_forall_monotone` over a filtered finite predicate. -/
private lemma byCutoff_forall_pred_monotone {α : Type} [Fintype α]
    {time : Nat → ℝ≥0} {first length : Nat} {T : ℝ≥0}
    (hBase : time first ≤ T)
    (Q : α → Prop) (P : α → Nat → Prop)
    (hMono : ∀ a, Q a → ∀ m1 m2, m1 ≤ m2 → m2 ≤ length → P a m1 → P a m2)
    (hAll : ∀ a, Q a → ByCutoff time first length T (P a)) :
    ByCutoff time first length T (fun m => ∀ a, Q a → P a m) := by
  classical
  apply byCutoff_forall_monotone hBase (fun a m => Q a → P a m)
  · intro a m1 m2 h12 h2 hImp hQa
    exact hMono a hQa m1 m2 h12 h2 (hImp hQa)
  · intro a
    by_cases hQa : Q a
    · exact byCutoff_imp (fun _ _ hP _ => hP) (hAll a hQa)
    · exact Or.inr ⟨0, Nat.zero_le _, by simpa using hBase, fun h => (hQa h).elim⟩

end ByCutoffCombinators

section IntegratedSoundness

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {b : Block}
variable {old : Node → Option Nat} {parents : Node → Option Edge}
variable {r : Path (Integrated.Config Node Edge) (Integrated.Act Node Edge)}

/-- Walk soundness and `none`-distance implies `none`-parent in `Integrated`. -/
theorem integrated_distance_sound
    (run : r.IsExecution (Integrated.network G root b old parents))
    (oldExact : ∀ i d, old i = some d ↔ d ≤ b.base ∧ i ∈ frontier G root d)
    (parentsOnlyOld : ∀ i, old i = none → parents i = none)
    (n : Nat) :
    (∀ i d, (Integrated.node (r.stateAt n) i).search.work.distance = some d →
      HopWalk G root i d ∧ d ≤ b.limit) ∧
    (∀ i, (Integrated.node (r.stateAt n) i).search.work.distance = none →
      (Integrated.node (r.stateAt n) i).search.work.parent = none) ∧
    (∀ e fr, fr ∈ (Integrated.node (r.stateAt n) (G.source e)).search.work.pending e →
      HopWalk G root (G.source e) fr.distance ∧ fr.base = b.base ∧ fr.distance < b.limit) ∧
    (∀ e fr, Integrated.Frame.work (.search fr) ∈ Integrated.transit (r.stateAt n) e →
      HopWalk G root (G.source e) fr.distance ∧ fr.base = b.base ∧ fr.distance < b.limit) := by
  induction n with
  | zero =>
    have hInitN : ∀ i, Integrated.node (r.stateAt 0) i = Integrated.makeInitial G old parents i :=
      fun i => run.1 (.inl i)
    have hInitW : ∀ e, Integrated.transit (r.stateAt 0) e = [] :=
      fun e => run.1 (.inr e)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i d hD
      rw [hInitN i] at hD
      simp only [Integrated.makeInitial] at hD
      have hEx := (oldExact i d).mp hD
      exact ⟨hEx.2.1, hEx.1.trans (Nat.le_add_right b.base b.width)⟩
    · intro i hNone
      rw [hInitN i] at hNone ⊢
      simp only [Integrated.makeInitial] at hNone ⊢
      exact parentsOnlyOld i hNone
    · intro e fr hMem
      rw [hInitN (G.source e)] at hMem
      simp [Integrated.makeInitial] at hMem
    · intro e fr hMem
      rw [hInitW e] at hMem
      cases hMem
  | succ k ih =>
    rcases ih with ⟨hDist, hParNone, hPend, hWire⟩
    cases hEv : r.events.get? k with
    | none =>
      have hSt : r.stateAt (k + 1) = r.stateAt k := by simp [Path.stateAt, hEv]
      simpa [hSt] using And.intro hDist (And.intro hParNone (And.intro hPend hWire))
    | some ev =>
      rcases ev with ⟨act, u⟩
      have hPost : r.stateAt (k + 1) = u := by simp [Path.stateAt, hEv]
      rw [hPost]
      have hStep := run.2 k act u hEv
      have hOtherN : ∀ i, (Integrated.process G root b old parents i).role act = .absent →
          Integrated.node u i = Integrated.node (r.stateAt k) i := by
        intro i hAbs
        have hP : Participates (Integrated.process G root b old parents i)
            (Integrated.node (r.stateAt k) i) act (Integrated.node u i) := hStep.2 (.inl i)
        unfold Participates at hP; simp only [hAbs, ↓reduceIte] at hP; exact hP
      have hOtherW : ∀ e, (∀ f, act ≠ .send e f ∧ act ≠ .receive e f) →
          Integrated.transit u e = Integrated.transit (r.stateAt k) e := by
        intro e hO
        have hP : Participates (PointToPoint.fifo e : Automaton (List Integrated.Frame) (Integrated.Act Node Edge))
            (Integrated.transit (r.stateAt k) e) act (Integrated.transit u e) := hStep.2 (.inr e)
        cases act with
        | send e' f =>
          have hNe : e' ≠ e := fun h => (hO f).1 (by rw [h])
          simpa [Participates, LabeledFIFO.channel, PointToPoint.port, hNe] using hP
        | receive e' f =>
          have hNe : e' ≠ e := fun h => (hO f).2 (by rw [h])
          simpa [Participates, LabeledFIFO.channel, PointToPoint.port, hNe] using hP
        | internal _ _ | respond _ _ | stop _ =>
          simpa [Participates, LabeledFIFO.channel, PointToPoint.port] using hP
        | invoke _ x => exact x.elim
      have hActAux : ∀ i,
          (Integrated.activate G b old i (Integrated.node (r.stateAt k) i)).search.work.distance =
            (Integrated.node (r.stateAt k) i).search.work.distance ∧
          (Integrated.activate G b old i (Integrated.node (r.stateAt k) i)).search.work.parent =
            (Integrated.node (r.stateAt k) i).search.work.parent ∧
          ∀ e fr, G.source e = i →
            fr ∈ (Integrated.activate G b old i (Integrated.node (r.stateAt k) i)).search.work.pending e →
            HopWalk G root i fr.distance ∧ fr.base = b.base ∧ fr.distance < b.limit := by
        intro i
        unfold Integrated.activate DelayedSeed.activate DelayedSeed.project
        split_ifs with hSt hBase
        · refine ⟨rfl, rfl, fun e fr hSrc hMem => by subst hSrc; exact hPend e fr hMem⟩
        · refine ⟨rfl, rfl, ?_⟩
          intro e fr hSrc hMem
          subst hSrc
          simp only [HybridBFS.advertise] at hMem
          split_ifs at hMem with hAdv
          · rcases List.mem_append.mp hMem with hOldM | hNewM
            · exact hPend e fr hOldM
            · simp only [List.mem_singleton] at hNewM; subst hNewM
              have hBaseEq : old (G.source e) = some b.base := of_decide_eq_true hBase.1
              exact ⟨((oldExact (G.source e) b.base).mp hBaseEq).2.1, rfl, hAdv.2⟩
          · exact hPend e fr hMem
        · refine ⟨rfl, rfl, fun e fr hSrc hMem => by subst hSrc; exact hPend e fr hMem⟩
      have hLocI : ∀ i, (Integrated.process G root b old parents i).role act ≠ .absent →
          Integrated.localStep G root b old parents i (Integrated.node (r.stateAt k) i) act (Integrated.node u i) := by
        intro i hNA
        have hP : Participates (Integrated.process G root b old parents i)
            (Integrated.node (r.stateAt k) i) act (Integrated.node u i) := hStep.2 (.inl i)
        unfold Participates at hP; simp only [hNA, ↓reduceIte] at hP; exact hP
      cases act with
      | invoke _ x => exact x.elim
      | stop j =>
        have hNs : ∀ i, (Integrated.node u i).search = (Integrated.node (r.stateAt k) i).search := by
          intro i
          by_cases hi : j = i
          · subst hi
            have hP := hLocI j (by simp [Integrated.process, PointToPoint.role, PointToPoint.control, PointToPoint.listener])
            rcases hP with ⟨_, hEq⟩; rw [hEq]
          · rw [hOtherN i (by simp [Integrated.process, PointToPoint.role, PointToPoint.control, PointToPoint.listener, hi])]
        have hWs : ∀ e, Integrated.transit u e = Integrated.transit (r.stateAt k) e :=
          fun e => hOtherW e (fun _ => ⟨by simp, by simp⟩)
        exact ⟨fun i d h => hDist i d (by rw [← hNs i]; exact h),
          fun i h => by rw [hNs i]; exact hParNone i (by rw [← hNs i]; exact h),
          fun e fr h => hPend e fr (by rw [← hNs (G.source e)]; exact h),
          fun e fr h => hWire e fr (by rw [← hWs e]; exact h)⟩
      | respond j x =>
        cases x
        have hNs : ∀ i, (Integrated.node u i).search = (Integrated.node (r.stateAt k) i).search := by
          intro i
          by_cases hi : j = i
          · subst hi
            have hP := hLocI j (by simp [Integrated.process, PointToPoint.role, PointToPoint.control])
            rcases hP with ⟨_, _, _, _, _, _, hEq⟩; rw [hEq]
          · rw [hOtherN i (by simp [Integrated.process, PointToPoint.role, PointToPoint.control, PointToPoint.listener, hi])]
        have hWs : ∀ e, Integrated.transit u e = Integrated.transit (r.stateAt k) e :=
          fun e => hOtherW e (fun _ => ⟨by simp, by simp⟩)
        exact ⟨fun i d h => hDist i d (by rw [← hNs i]; exact h),
          fun i h => by rw [hNs i]; exact hParNone i (by rw [← hNs i]; exact h),
          fun e fr h => hPend e fr (by rw [← hNs (G.source e)]; exact h),
          fun e fr h => hWire e fr (by rw [← hWs e]; exact h)⟩
      | internal j c =>
        have hWs : ∀ e, Integrated.transit u e = Integrated.transit (r.stateAt k) e :=
          fun e => hOtherW e (fun _ => ⟨by simp, by simp⟩)
        cases c with
        | release =>
          have hNs : ∀ i, (Integrated.node u i).search = (Integrated.node (r.stateAt k) i).search := by
            intro i
            by_cases hi : j = i
            · subst hi
              have hP := hLocI j (by simp [Integrated.process, PointToPoint.role, PointToPoint.control])
              rcases hP with ⟨_, _, _, _, _, _, hEq⟩; rw [hEq]
            · rw [hOtherN i (by simp [Integrated.process, PointToPoint.role, PointToPoint.control, PointToPoint.listener, hi])]
          exact ⟨fun i d h => hDist i d (by rw [← hNs i]; exact h),
            fun i h => by rw [hNs i]; exact hParNone i (by rw [← hNs i]; exact h),
            fun e fr h => hPend e fr (by rw [← hNs (G.source e)]; exact h),
            fun e fr h => hWire e fr (by rw [← hWs e]; exact h)⟩
        | begin =>
          have hP := hLocI j (by simp [Integrated.process, PointToPoint.role, PointToPoint.control])
          rcases hP with ⟨_, _, _, _, hEqJ⟩
          refine ⟨?_, ?_, ?_, fun e fr h => hWire e fr (by rw [← hWs e]; exact h)⟩
          · intro i d hD
            by_cases hi : j = i
            · subst hi; rw [hEqJ, (hActAux j).1] at hD; exact hDist j d hD
            · rw [hOtherN i (by simp [Integrated.process, PointToPoint.role, PointToPoint.control, PointToPoint.listener, hi])] at hD
              exact hDist i d hD
          · intro i hNone
            by_cases hi : j = i
            · subst hi; rw [hEqJ, (hActAux j).1] at hNone; rw [hEqJ, (hActAux j).2.1]; exact hParNone j hNone
            · rw [hOtherN i (by simp [Integrated.process, PointToPoint.role, PointToPoint.control, PointToPoint.listener, hi])] at hNone ⊢
              exact hParNone i hNone
          · intro e fr hMem
            by_cases hi : j = G.source e
            · subst hi; rw [hEqJ] at hMem; exact (hActAux (G.source e)).2.2 e fr rfl hMem
            · rw [hOtherN (G.source e) (by simp [Integrated.process, PointToPoint.role, PointToPoint.control, PointToPoint.listener, hi])] at hMem
              exact hPend e fr hMem
      | send e0 f0 =>
        have hApp : Integrated.transit u e0 = Integrated.transit (r.stateAt k) e0 ++ [f0] := by
          have hP : Participates (PointToPoint.fifo e0 : Automaton (List Integrated.Frame) (Integrated.Act Node Edge))
              (Integrated.transit (r.stateAt k) e0) (.send e0 f0) (Integrated.transit u e0) := hStep.2 (.inr e0)
          simpa [Participates, LabeledFIFO.channel, PointToPoint.port, SerialFIFO.single, SerialFIFO.channel] using hP
        have hP := hLocI (G.source e0) (by simp [Integrated.process, PointToPoint.role, PointToPoint.control])
        have hDistPar : ∀ i,
            (Integrated.node u i).search.work.distance = (Integrated.node (r.stateAt k) i).search.work.distance ∧
            (Integrated.node u i).search.work.parent = (Integrated.node (r.stateAt k) i).search.work.parent ∧
            ∀ e fr, G.source e = i → fr ∈ (Integrated.node u i).search.work.pending e →
              fr ∈ (Integrated.node (r.stateAt k) i).search.work.pending e := by
          intro i
          by_cases hi : G.source e0 = i
          · subst hi
            cases f0 with
            | acknowledgment =>
              rcases hP with ⟨_, _, _, hEq⟩; rw [hEq]; exact ⟨rfl, rfl, fun _ _ _ h => h⟩
            | work job =>
              cases job with
              | wake _ =>
                rcases hP with ⟨_, _, _, _, _, hEq⟩; rw [hEq]; exact ⟨rfl, rfl, fun _ _ _ h => h⟩
              | register _ =>
                rcases hP with ⟨_, _, _, _, _, hEq⟩; rw [hEq]; exact ⟨rfl, rfl, fun _ _ _ h => h⟩
              | search fr0 =>
                rcases hP with ⟨_, _, _, tl, hHd, hEq⟩
                rw [hEq]
                refine ⟨rfl, rfl, ?_⟩
                intro e fr _ hMem
                by_cases hE : e = e0
                · subst hE; simp only [Function.update_self] at hMem
                  rw [hHd]; exact List.mem_cons_of_mem _ hMem
                · simpa [Function.update_of_ne hE] using hMem
          · rw [hOtherN i (by simp [Integrated.process, PointToPoint.role, PointToPoint.control, PointToPoint.listener, hi])]
            exact ⟨rfl, rfl, fun _ _ _ h => h⟩
        refine ⟨fun i d h => hDist i d ((hDistPar i).1 ▸ h),
          fun i h => (hDistPar i).2.1.trans (hParNone i ((hDistPar i).1 ▸ h)),
          fun e fr h => hPend e fr ((hDistPar (G.source e)).2.2 e fr rfl h), ?_⟩
        intro e fr hMem
        by_cases hE : e = e0
        · subst hE
          rw [hApp] at hMem
          rcases List.mem_append.mp hMem with hOldM | hNewM
          · exact hWire e fr hOldM
          · simp only [List.mem_singleton] at hNewM; subst hNewM
            rcases hP with ⟨_, _, _, tl, hHd, _⟩
            exact hPend e fr (by rw [hHd]; exact List.mem_cons_self ..)
        · rw [hOtherW e (fun _ => ⟨fun h => hE (by cases h; rfl), by simp⟩)] at hMem
          exact hWire e fr hMem
      | receive e0 f0 =>
        have hPop : Integrated.transit (r.stateAt k) e0 = f0 :: Integrated.transit u e0 := by
          have hP : Participates (PointToPoint.fifo e0 : Automaton (List Integrated.Frame) (Integrated.Act Node Edge))
              (Integrated.transit (r.stateAt k) e0) (.receive e0 f0) (Integrated.transit u e0) := hStep.2 (.inr e0)
          simpa [Participates, LabeledFIFO.channel, PointToPoint.port, SerialFIFO.single, SerialFIFO.channel] using hP
        have hWire' : ∀ e fr, Integrated.Frame.work (.search fr) ∈ Integrated.transit u e →
            HopWalk G root (G.source e) fr.distance ∧ fr.base = b.base ∧ fr.distance < b.limit := by
          intro e fr hMem
          by_cases hE : e = e0
          · subst hE; exact hWire e fr (by rw [hPop]; exact List.mem_cons_of_mem _ hMem)
          · rw [hOtherW e (fun _ => ⟨by simp, fun h => hE (by cases h; rfl)⟩)] at hMem
            exact hWire e fr hMem
        have hP := hLocI (G.target e0) (by simp [Integrated.process, PointToPoint.role, PointToPoint.control, PointToPoint.listener])
        cases f0 with
        | acknowledgment =>
          rcases hP with ⟨_, hEq⟩
          have hNs : ∀ i, (Integrated.node u i).search = (Integrated.node (r.stateAt k) i).search := by
            intro i
            by_cases hi : G.target e0 = i
            · subst hi; rw [hEq]
            · rw [hOtherN i (by simp [Integrated.process, PointToPoint.role, PointToPoint.control, PointToPoint.listener, hi])]
          exact ⟨fun i d h => hDist i d (by rw [← hNs i]; exact h),
            fun i h => by rw [hNs i]; exact hParNone i (by rw [← hNs i]; exact h),
            fun e fr h => hPend e fr (by rw [← hNs (G.source e)]; exact h), hWire'⟩
        | work job =>
          rcases hP with ⟨_, hEq⟩
          have hEng : ∀ st : Integrated.LocalState Edge,
              (Integrated.engageOrAck G root (G.target e0) e0 st).search = st.search := by
            intro st; unfold Integrated.engageOrAck; split_ifs <;> rfl
          have hTgt : (∀ d, (Integrated.node u (G.target e0)).search.work.distance = some d →
                HopWalk G root (G.target e0) d ∧ d ≤ b.limit) ∧
              ((Integrated.node u (G.target e0)).search.work.distance = none →
                (Integrated.node u (G.target e0)).search.work.parent = none) ∧
              (∀ e fr, G.source e = G.target e0 →
                fr ∈ (Integrated.node u (G.target e0)).search.work.pending e →
                HopWalk G root (G.target e0) fr.distance ∧ fr.base = b.base ∧ fr.distance < b.limit) := by
            rw [hEq]; unfold Integrated.receiveWork
            by_cases hStop : (Integrated.node (r.stateAt k) (G.target e0)).stopped = true
            · simp only [hStop, ↓reduceIte]
              exact ⟨hDist (G.target e0), hParNone (G.target e0), fun e fr hSrc h => by rw [← hSrc]; exact hPend e fr (by rw [hSrc]; exact h)⟩
            · simp only [hStop, Bool.false_eq_true, ↓reduceIte]
              cases job with
              | register _ =>
                simp only [Integrated.perform, hEng]
                exact ⟨hDist (G.target e0), hParNone (G.target e0), fun e fr hSrc h => by rw [← hSrc]; exact hPend e fr (by rw [hSrc]; exact h)⟩
              | wake tag =>
                simp only [Integrated.perform]
                by_cases hW : tag = b.base ∧ parents (G.target e0) = some e0
                · simp only [hW.1, hW.2, and_self, ↓reduceIte, hEng]
                  exact ⟨fun d h => hDist _ d ((hActAux _).1 ▸ h),
                    fun h => (hActAux _).2.1.trans (hParNone _ ((hActAux _).1 ▸ h)),
                    (hActAux _).2.2⟩
                · simp only [hW, ↓reduceIte, hEng]
                  exact ⟨hDist (G.target e0), hParNone (G.target e0), fun e fr hSrc h => by rw [← hSrc]; exact hPend e fr (by rw [hSrc]; exact h)⟩
              | search fr0 =>
                simp only [Integrated.perform, hEng]
                have hFr0 := hWire e0 fr0 (by rw [hPop]; exact List.mem_cons_self ..)
                unfold DelayedSeed.acceptSearch HybridBFS.receive
                dsimp only
                split_ifs with hAcc
                · refine ⟨?_, ?_, ?_⟩
                  · intro d hD; cases Option.some.inj hD
                    exact ⟨.extend (e := e0) hFr0.1, hAcc.2.2.1⟩
                  · intro hNone; cases hNone
                  · intro e fr hSrc hMem
                    simp only [HybridBFS.advertise] at hMem
                    split_ifs at hMem with hAdv
                    · rcases List.mem_append.mp hMem with hOldM | hNewM
                      · rw [← hSrc]; exact hPend e fr (by rw [hSrc]; exact hOldM)
                      · simp only [List.mem_singleton] at hNewM; subst hNewM
                        exact ⟨.extend (e := e0) hFr0.1, rfl, hAdv.2⟩
                    · rw [← hSrc]; exact hPend e fr (by rw [hSrc]; exact hMem)
                · exact ⟨hDist (G.target e0), hParNone (G.target e0), fun e fr hSrc h => by rw [← hSrc]; exact hPend e fr (by rw [hSrc]; exact h)⟩
          refine ⟨?_, ?_, ?_, hWire'⟩
          · intro i d hD
            by_cases hi : G.target e0 = i
            · subst hi; exact hTgt.1 d hD
            · rw [hOtherN i (by simp [Integrated.process, PointToPoint.role, PointToPoint.control, PointToPoint.listener, hi])] at hD
              exact hDist i d hD
          · intro i hNone
            by_cases hi : G.target e0 = i
            · subst hi; exact hTgt.2.1 hNone
            · rw [hOtherN i (by simp [Integrated.process, PointToPoint.role, PointToPoint.control, PointToPoint.listener, hi])] at hNone ⊢
              exact hParNone i hNone
          · intro e fr hMem
            by_cases hi : G.target e0 = G.source e
            · rw [← hi] at hMem ⊢; exact hTgt.2.2 e fr hi.symm hMem
            · rw [hOtherN (G.source e) (by simp [Integrated.process, PointToPoint.role, PointToPoint.control, PointToPoint.listener, hi])] at hMem
              exact hPend e fr hMem

end IntegratedSoundness

section ParallelEpochPhases

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable [Fintype Node] [Fintype Edge]
variable {G : Wiring Node Edge} {root : Node} {width epoch : Nat}
variable {old : Node → Option Nat} {parents : Node → Option Edge}
variable {r : Path (Config Node Edge) (Act Node Edge)}
variable {bound : (tasks G root width).Task → Option Duration}
variable {time : Nat → ℝ≥0}

/-- Monotone state predicate: node `i` is in `epoch` and has `search.started = true`. -/
private def StartedAt (r : Path (Config Node Edge) (Act Node Edge))
    (epoch first : Nat) (i : Node) (m : Nat) : Prop :=
  (node (r.stateAt (first + m)) i).epoch = epoch ∧
    (node (r.stateAt (first + m)) i).core.search.started = true

/-- Monotone state predicate: node `i` is in `epoch` and has `distance = some d'` with `d' ≤ d`. -/
private def DistAtLe (r : Path (Config Node Edge) (Act Node Edge))
    (epoch first : Nat) (i : Node) (d m : Nat) : Prop :=
  (node (r.stateAt (first + m)) i).epoch = epoch ∧
    ∃ d', (node (r.stateAt (first + m)) i).core.search.work.distance = some d' ∧ d' ≤ d

omit [Fintype Node] [Fintype Edge] in
private lemma epoch_never_decreases {first length m1 m2 : Nat}
    (run : r.IsExecution (network G root width)) (noStops : NoStops r)
    (start : InBlock G root epoch old parents (r.stateAt first))
    (window : PhaseWindow r root epoch first length)
    (h12 : m1 ≤ m2) (h2 : m2 ≤ length) (i : Node)
    (hEp : (node (r.stateAt (first + m1)) i).epoch = epoch) :
    (node (r.stateAt (first + m2)) i).epoch = epoch := by
  induction m2, h12 using Nat.le_induction with
  | base => exact hEp
  | succ k hk ih =>
    have hK := ih (Nat.le_of_succ_le h2)
    have hBnd := (actual_phase_interval run noStops start window (k + 1) h2).epochBound i
    cases hEv : r.events.get? (first + k) with
    | none => simpa [Path.stateAt, hEv] using hK
    | some ev =>
      rcases ev with ⟨a, u⟩
      have hPost : r.stateAt (first + k + 1) = u := by simp [Path.stateAt, hEv]
      have hStep := run.2 _ _ _ hEv
      by_cases hAct : actor G a = i
      · have hLoc := hAct ▸ actor_step hStep
        rcases local_epoch_change hLoc with hSame | hAdv | hRcv
        · rw [show first + (k + 1) = first + k + 1 by omega, hPost]; exact hSame.trans hK
        · rw [show first + (k + 1) = first + k + 1 by omega, hPost] at hBnd
          rw [hAdv.2.2.1, hK] at hBnd; omega
        · rw [show first + (k + 1) = first + k + 1 by omega, hPost] at hBnd
          rw [hK] at hRcv; omega
      · have hO := other_endpoint hStep hAct
        rw [show first + (k + 1) = first + k + 1 by omega, hPost, hO]; exact hK

omit [Fintype Node] [Fintype Edge] in
private lemma startedAt_mono {first length m1 m2 : Nat}
    (run : r.IsExecution (network G root width)) (noStops : NoStops r)
    (start : InBlock G root epoch old parents (r.stateAt first))
    (window : PhaseWindow r root epoch first length)
    (h12 : m1 ≤ m2) (h2 : m2 ≤ length) (i : Node)
    (h : StartedAt r epoch first i m1) :
    StartedAt r epoch first i m2 := by
  induction m2, h12 using Nat.le_induction with
  | base => exact h
  | succ k hk ih =>
    have hK := ih (Nat.le_of_succ_le h2)
    have hEpNext := epoch_never_decreases run noStops start window (Nat.le_succ k) h2 i hK.1
    refine ⟨hEpNext, ?_⟩
    cases hEv : r.events.get? (first + k) with
    | none => simpa [Path.stateAt, hEv] using hK.2
    | some ev =>
      rcases ev with ⟨a, u⟩
      have hPost : r.stateAt (first + k + 1) = u := by simp [Path.stateAt, hEv]
      have hStep := run.2 _ _ _ hEv
      rw [show first + (k + 1) = first + k + 1 by omega, hPost]
      by_cases hAct : actor G a = i
      · have hLoc := hAct ▸ actor_step hStep
        cases a with
        | invoke _ x => exact x.elim
        | stop _ => rcases hLoc with ⟨_, hEq⟩; rw [hEq]; exact hK.2
        | respond _ _ => rcases hLoc with ⟨_, _, _, _, _, hEq⟩; rw [hEq]; exact hK.2
        | internal _ c =>
          cases c with
          | advance =>
            rcases hLoc with ⟨_, _, _, _, _, _, _, hEq⟩
            rw [show first + (k + 1) = first + k + 1 by omega, hPost, hEq] at hEpNext
            simp [reset, hK.1] at hEpNext
          | finish =>
            rcases hLoc with ⟨_, _, _, _, _, _, _, hEq⟩
            rw [hEq]; exact hK.2
          | close =>
            rcases hLoc with ⟨_, _, next, hIn, hEq⟩
            rcases hIn with ⟨_, _, _, _, _, _, hN⟩
            rw [hEq, hN]; exact hK.2
          | block cmd =>
            rcases hLoc with ⟨_, _, next, hIn, hEq⟩
            cases cmd with
            | begin => rcases hIn with ⟨_, _, _, _, hN⟩; rw [hEq, hN]; simp [Integrated.activate, hK.2]
            | release => rcases hIn with ⟨_, _, _, _, _, _, hN⟩; rw [hEq, hN]; exact hK.2
        | send _ p =>
          rcases p with ⟨_, pay⟩
          cases pay with
          | finish => rcases hLoc with ⟨_, _, _, _, _, hEq⟩; rw [hEq]; exact hK.2
          | work job =>
            rcases hLoc with ⟨_, _, _, next, hIn, hEq⟩
            cases job with
            | wake _ => rcases hIn with ⟨_, _, _, _, _, hN⟩; rw [hEq, hN]; exact hK.2
            | search _ => rcases hIn with ⟨_, _, _, _, _, hN⟩; rw [hEq, hN]; exact hK.2
            | register _ => rcases hIn with ⟨_, _, _, _, _, hN⟩; rw [hEq, hN]; exact hK.2
          | ack _ =>
            rcases hLoc with ⟨_, _, _, _, next, hIn, hEq⟩
            rcases hIn with ⟨_, _, _, hN⟩; rw [hEq, hN]; exact hK.2
        | receive e p =>
          rcases hLoc with ⟨_, hEq⟩
          rw [hEq]; unfold receivePacket
          by_cases hDis : ((node (r.stateAt (first + k)) i).core.stopped ||
              (node (r.stateAt (first + k)) i).finished) = true
          · simp only [hDis, ↓reduceIte]; exact hK.2
          · simp only [hDis, Bool.false_eq_true, ↓reduceIte]
            cases hP : p.payload with
            | finish => split_ifs <;> exact hK.2
            | ack _ => split_ifs <;> exact hK.2
            | work job =>
              by_cases hSame : p.epoch = (node (r.stateAt (first + k)) i).epoch
              · simp only [hSame, ↓reduceIte, acceptWork, Integrated.receiveWork]
                split_ifs with hSt
                · exact hK.2
                · have hEng : ∀ st : Integrated.LocalState Edge,
                      (Integrated.engageOrAck G root i e st).search = st.search := by
                    intro st; unfold Integrated.engageOrAck; split_ifs <;> rfl
                  cases job with
                  | register _ => simp [Integrated.perform, hEng, hK.2]
                  | search _ => simp [Integrated.perform, hEng, DelayedSeed.acceptSearch, hK.2]
                  | wake _ =>
                    simp only [Integrated.perform]
                    split_ifs
                    · simp [Integrated.activate, hEng, hK.2]
                    · simp [hEng, hK.2]
              · have hNotGt : ¬ (node (r.stateAt (first + k)) i).epoch < p.epoch := by
                  have hTag := (actual_phase_interval run noStops start window k (Nat.le_of_succ_le h2)).tagged e
                  have hPop : transit (r.stateAt (first + k)) e = p :: transit u e := by
                    have physical : Participates (PointToPoint.fifo e : Automaton (List Packet) (Act Node Edge))
                        (transit (r.stateAt (first + k)) e) (.receive e p) (transit u e) := hStep.2 (.inr e)
                    simpa [Participates, LabeledFIFO.channel, PointToPoint.port, SerialFIFO.single, SerialFIFO.channel] using physical
                  have hEpP := (hTag p (by rw [hPop]; exact List.mem_cons_self ..)).1
                  have hEpK1 := hK.1
                  omega
                simp only [hSame, hNotGt, false_and, ↓reduceIte]; exact hK.2
      · rw [other_endpoint hStep hAct]; exact hK.2

omit [Fintype Node] [Fintype Edge] in
private lemma distAtLe_mono {first length m1 m2 : Nat}
    (run : r.IsExecution (network G root width)) (noStops : NoStops r)
    (start : InBlock G root epoch old parents (r.stateAt first))
    (window : PhaseWindow r root epoch first length)
    (h12 : m1 ≤ m2) (h2 : m2 ≤ length) (i : Node) (d : Nat)
    (h : DistAtLe r epoch first i d m1) :
    DistAtLe r epoch first i d m2 := by
  induction m2, h12 using Nat.le_induction with
  | base => exact h
  | succ k hk ih =>
    have hK := ih (Nat.le_of_succ_le h2)
    rcases hK with ⟨hEpK, d0, hDistK, hd0Le⟩
    have hEpNext := epoch_never_decreases run noStops start window (Nat.le_succ k) h2 i hEpK
    refine ⟨hEpNext, ?_⟩
    cases hEv : r.events.get? (first + k) with
    | none => exact ⟨d0, by simpa [Path.stateAt, hEv] using hDistK, hd0Le⟩
    | some ev =>
      rcases ev with ⟨a, u⟩
      have hPost : r.stateAt (first + k + 1) = u := by simp [Path.stateAt, hEv]
      have hStep := run.2 _ _ _ hEv
      rw [show first + (k + 1) = first + k + 1 by omega, hPost]
      by_cases hAct : actor G a = i
      · have hLoc := hAct ▸ actor_step hStep
        cases a with
        | invoke _ x => exact x.elim
        | stop _ => rcases hLoc with ⟨_, hEq⟩; exact ⟨d0, by rw [hEq]; exact hDistK, hd0Le⟩
        | respond _ _ => rcases hLoc with ⟨_, _, _, _, _, hEq⟩; exact ⟨d0, by rw [hEq]; exact hDistK, hd0Le⟩
        | internal _ c =>
          cases c with
          | advance =>
            rcases hLoc with ⟨_, _, _, _, _, _, _, hEq⟩
            rw [show first + (k + 1) = first + k + 1 by omega, hPost, hEq] at hEpNext
            simp [reset, hEpK] at hEpNext
          | finish => rcases hLoc with ⟨_, _, _, _, _, _, _, hEq⟩; exact ⟨d0, by rw [hEq]; exact hDistK, hd0Le⟩
          | close =>
            rcases hLoc with ⟨_, _, next, hIn, hEq⟩
            rcases hIn with ⟨_, _, _, _, _, _, hN⟩
            exact ⟨d0, by rw [hEq, hN]; exact hDistK, hd0Le⟩
          | block cmd =>
            rcases hLoc with ⟨_, _, next, hIn, hEq⟩
            cases cmd with
            | begin =>
              rcases hIn with ⟨_, _, _, _, hN⟩
              have hKeep : (Integrated.activate G (blockAt width (node (r.stateAt (first + k)) i).epoch)
                  (fun _ => (node (r.stateAt (first + k)) i).startDepth) i
                  (node (r.stateAt (first + k)) i).core).search.work.distance = some d0 := by
                unfold Integrated.activate DelayedSeed.activate DelayedSeed.project
                split_ifs <;> exact hDistK
              exact ⟨d0, by rw [hEq, hN]; exact hKeep, hd0Le⟩
            | release =>
              rcases hIn with ⟨_, _, _, _, _, _, hN⟩
              exact ⟨d0, by rw [hEq, hN]; exact hDistK, hd0Le⟩
        | send _ p =>
          rcases p with ⟨_, pay⟩
          cases pay with
          | finish => rcases hLoc with ⟨_, _, _, _, _, hEq⟩; exact ⟨d0, by rw [hEq]; exact hDistK, hd0Le⟩
          | work job =>
            rcases hLoc with ⟨_, _, _, next, hIn, hEq⟩
            cases job with
            | wake _ => rcases hIn with ⟨_, _, _, _, _, hN⟩; exact ⟨d0, by rw [hEq, hN]; exact hDistK, hd0Le⟩
            | search _ => rcases hIn with ⟨_, _, _, _, _, hN⟩; exact ⟨d0, by rw [hEq, hN]; exact hDistK, hd0Le⟩
            | register _ => rcases hIn with ⟨_, _, _, _, _, hN⟩; exact ⟨d0, by rw [hEq, hN]; exact hDistK, hd0Le⟩
          | ack _ =>
            rcases hLoc with ⟨_, _, _, _, next, hIn, hEq⟩
            rcases hIn with ⟨_, _, _, hN⟩; exact ⟨d0, by rw [hEq, hN]; exact hDistK, hd0Le⟩
        | receive e p =>
          rcases hLoc with ⟨_, hEq⟩
          rw [hEq]; unfold receivePacket
          by_cases hDis : ((node (r.stateAt (first + k)) i).core.stopped ||
              (node (r.stateAt (first + k)) i).finished) = true
          · simp only [hDis, ↓reduceIte]; exact ⟨d0, hDistK, hd0Le⟩
          · simp only [hDis, Bool.false_eq_true, ↓reduceIte]
            cases hP : p.payload with
            | finish => split_ifs <;> exact ⟨d0, hDistK, hd0Le⟩
            | ack _ => split_ifs <;> exact ⟨d0, hDistK, hd0Le⟩
            | work job =>
              by_cases hSame : p.epoch = (node (r.stateAt (first + k)) i).epoch
              · simp only [hSame, ↓reduceIte, acceptWork, Integrated.receiveWork]
                split_ifs with hSt
                · exact ⟨d0, hDistK, hd0Le⟩
                · have hEng : ∀ st : Integrated.LocalState Edge,
                      (Integrated.engageOrAck G root i e st).search = st.search := by
                    intro st; unfold Integrated.engageOrAck; split_ifs <;> rfl
                  cases job with
                  | register _ => exact ⟨d0, by simp [Integrated.perform, hEng, hDistK], hd0Le⟩
                  | wake _ =>
                    simp only [Integrated.perform, hEng]
                    split_ifs
                    · have hKeep : (Integrated.activate G (blockAt width (node (r.stateAt (first + k)) i).epoch)
                          (fun _ => (node (r.stateAt (first + k)) i).startDepth) i
                          (node (r.stateAt (first + k)) i).core).search.work.distance = some d0 := by
                        unfold Integrated.activate DelayedSeed.activate DelayedSeed.project
                        split_ifs <;> exact hDistK
                      exact ⟨d0, hKeep, hd0Le⟩
                    · exact ⟨d0, hDistK, hd0Le⟩
                  | search fr =>
                    simp only [Integrated.perform, hEng]
                    unfold DelayedSeed.acceptSearch HybridBFS.receive
                    dsimp only
                    split_ifs with hAcc
                    · have hBet := hAcc.2.2.2; rw [hDistK] at hBet
                      exact ⟨fr.distance + 1, rfl, by change fr.distance + 1 < d0 at hBet; omega⟩
                    · exact ⟨d0, hDistK, hd0Le⟩
              · have hNotGt : ¬ (node (r.stateAt (first + k)) i).epoch < p.epoch := by
                  have hTag := (actual_phase_interval run noStops start window k (Nat.le_of_succ_le h2)).tagged e
                  have hPop : transit (r.stateAt (first + k)) e = p :: transit u e := by
                    have physical : Participates (PointToPoint.fifo e : Automaton (List Packet) (Act Node Edge))
                        (transit (r.stateAt (first + k)) e) (.receive e p) (transit u e) := hStep.2 (.inr e)
                    simpa [Participates, LabeledFIFO.channel, PointToPoint.port, SerialFIFO.single, SerialFIFO.channel] using physical
                  have hEpP := (hTag p (by rw [hPop]; exact List.mem_cons_self ..)).1
                  omega
                simp only [hSame, hNotGt, false_and, ↓reduceIte]; exact ⟨d0, hDistK, hd0Le⟩
      · rw [other_endpoint hStep hAct]; exact ⟨d0, hDistK, hd0Le⟩

/-- Phase 1 base: root executes `.block .begin` (latching `started = true`) within `ell`. -/
private lemma epoch_root_started_by {first length : Nat} {ell : ℝ≥0}
    (run : r.IsExecution (network G root width)) (noStops : NoStops r)
    (clock : r.Admissible (tasks G root width) bound time)
    (start : InBlock G root epoch old parents (r.stateAt first))
    (window : PhaseWindow r root epoch first length)
    (beginCap : ∃ b, bound ⟨.inl root, .inr (.inr (.inr (.inl (.block .begin))))⟩ = some b ∧ b.val ≤ ell) :
    ByCutoff time first length (time first + ell) (StartedAt r epoch first root) := by
  by_cases hSt0 : (node (r.stateAt first) root).core.search.started = true
  · exact Or.inr ⟨0, Nat.zero_le _, le_add_of_nonneg_right zero_le,
      ⟨(window.active 0 (Nat.zero_le _)).1, hSt0⟩⟩
  · have hStF : (node (r.stateAt first) root).core.search.started = false := Bool.eq_false_iff.mpr hSt0
    obtain ⟨bDur, hbEq, hbLe⟩ := beginCap
    let localTask : Task G root := .inr (.inr (.inr (.inl (.block .begin))))
    let c : (tasks G root width).Task := ⟨.inl root, localTask⟩
    have mkEn : ∀ m ≤ length, (node (r.stateAt (first + m)) root).core.search.started = false →
        (tasks G root width).Enabled c (r.stateAt (first + m)) := by
      intro m hm hSF
      have hIn := actual_phase_interval run noStops start window m hm
      let s := r.stateAt (first + m)
      let family := PointToPoint.localTasks (endpoints G root width) (processTasks G root width)
      let nextCore := Integrated.activate G (blockAt width (node s root).epoch)
        (fun _ => (node s root).startDepth) root (node s root).core
      exact (family_task_enabled_iff (PointToPoint.compatible (endpoints G root width)) family
        s (.inl root) localTask).mpr
        ⟨.internal root (.block .begin), {node s root with core := nextCore},
          by simp [family, PointToPoint.localTasks, processTasks, taskOf, localTask],
          ⟨rfl, hIn.unfinished root, nextCore, ⟨rfl, rfl, hIn.running root, hSF, rfl⟩, rfl⟩⟩
    obtain ⟨j, hge, ⟨act, u, hEvJ, hMem | hDis⟩, hTimeJ⟩ :=
      clock.wait c first bDur hbEq (mkEn 0 (Nat.zero_le _) hStF)
    · have hTimeEll : time (j + 1) ≤ time first + ell := hTimeJ.trans (add_le_add le_rfl hbLe)
      by_cases hOut : first + length ≤ j + 1
      · exact Or.inl ((clock.mono hOut).trans hTimeEll)
      · push Not at hOut
        let m := j + 1 - first
        have hmEq : first + m = j + 1 := by omega
        have hmLe : m ≤ length := by omega
        change taskOf G root act = some localTask at hMem
        cases act with
        | internal i cmd =>
          by_cases hi : i = root
          · subst i
            cases cmd with
            | block bc =>
              cases bc with
              | begin =>
                have hLoc := actor_step (run.2 j (.internal root (.block .begin)) u hEvJ)
                dsimp only [actor] at hLoc
                rcases hLoc with ⟨_, _, nextCore, ⟨_, _, _, _, hNC⟩, hEqU⟩
                have hPost : r.stateAt (j + 1) = u := by simp [Path.stateAt, hEvJ]
                refine Or.inr ⟨m, hmLe, hmEq.symm ▸ hTimeEll,
                  (window.active m hmLe).1, ?_⟩
                rw [hmEq, hPost, hEqU, hNC]
                unfold Integrated.activate DelayedSeed.activate; split_ifs with hSt0
                · exact hSt0
                · rfl
              | release => simp [taskOf, localTask] at hMem
            | close | advance | finish => simp [taskOf, localTask] at hMem
          · simp [taskOf, hi, localTask] at hMem
        | send e' p' =>
          rcases p' with ⟨_, pay⟩
          cases pay <;> by_cases hEq : G.source e' = root <;> simp [taskOf, hEq, localTask] at hMem
        | respond i' _ => by_cases hEq : i' = root <;> simp [taskOf, hEq, localTask] at hMem
        | receive _ _ | stop _ => simp [taskOf, localTask] at hMem
        | invoke _ x => exact x.elim
    · have hTimeEll : time (j + 1) ≤ time first + ell := hTimeJ.trans (add_le_add le_rfl hbLe)
      by_cases hOut : first + length ≤ j + 1
      · exact Or.inl ((clock.mono hOut).trans hTimeEll)
      · push Not at hOut
        let m := j + 1 - first
        have hmEq : first + m = j + 1 := by omega
        have hmLe : m ≤ length := by omega
        rw [← Path.poststate hEvJ] at hDis
        have hStT : (node (r.stateAt (first + m)) root).core.search.started = true := by
          by_contra hF
          exact hDis (hmEq ▸ mkEn m hmLe (Bool.eq_false_iff.mpr hF))
        exact Or.inr ⟨m, hmLe, hmEq.symm ▸ hTimeEll, (window.active m hmLe).1, hStT⟩

omit [Fintype Node] [Fintype Edge] in
/-- Helper: if an old-tree node `p` with `old p = some d` (`d < b.base`) has started at `m`,
and `parents i = some e` (`G.source e = p`, `G.target e = i`), then either `.send e ⟨epoch, .work (.wake b.base)⟩`
already occurred in `[first, first + m)` or `wakePending e = true` at `first + m`. -/
private lemma wake_pending_or_sent {first length : Nat}
    (run : r.IsExecution (network G root width)) (noStops : NoStops r)
    (start : InBlock G root epoch old parents (r.stateAt first))
    (window : PhaseWindow r root epoch first length)
    (init : (Integrated.network G root (blockAt width epoch) old parents).initial
      (blockConfig epoch (r.stateAt first)))
    {e : Edge} (hPar : parents (G.target e) = some e)
    {m : Nat} (hm : m ≤ length) (hSt : StartedAt r epoch first (G.source e) m) :
    (node (r.stateAt (first + m)) (G.source e)).core.wakePending e = true ∨
    ∃ j, first ≤ j ∧ j < first + m ∧ ∃ u,
      r.events.get? j = some (.send e ⟨epoch, .work (.wake (blockAt width epoch).base)⟩, u) := by
  obtain ⟨path, pathRun, _, pathStates, _⟩ := actual_phase_execution run noStops start window init
  have hInv : ∀ k ≤ length,
      ((node (r.stateAt (first + k)) (G.source e)).epoch = epoch →
        (node (r.stateAt (first + k)) (G.source e)).core.oldChildren e = true) ∧
      ((node (r.stateAt (first + k)) (G.source e)).epoch = epoch ∧
        (node (r.stateAt (first + k)) (G.source e)).core.search.started = true →
        (node (r.stateAt (first + k)) (G.source e)).core.wakePending e = true ∨
        ∃ j, first ≤ j ∧ j < first + k ∧ ∃ u,
          r.events.get? j = some (.send e ⟨epoch, .work (.wake (blockAt width epoch).base)⟩, u)) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hInitSrc : Integrated.node (blockConfig epoch (r.stateAt first)) (G.source e) =
          Integrated.makeInitial G old parents (G.source e) := init (.inl (G.source e))
      refine ⟨?_, ?_⟩
      · intro hEp
        simp only [Nat.add_zero] at hEp
        have hEq : (node (r.stateAt first) (G.source e)).core =
            Integrated.makeInitial G old parents (G.source e) := by
          simpa [Integrated.node, blockConfig, phase_view_current hEp] using hInitSrc
        rw [Nat.add_zero, hEq]; simp [Integrated.makeInitial, hPar]
      · intro hSt0
        simp only [Nat.add_zero] at hSt0
        have hEq : (node (r.stateAt first) (G.source e)).core =
            Integrated.makeInitial G old parents (G.source e) := by
          simpa [Integrated.node, blockConfig, phase_view_current hSt0.1] using hInitSrc
        have hSF : (node (r.stateAt first) (G.source e)).core.search.started = false := by
          rw [hEq]; rfl
        rw [hSF] at hSt0; exact absurd hSt0.2 (by simp)
    | succ k' ih =>
      intro hk'
      obtain ⟨hOldChK, hWakeK⟩ := ih (Nat.le_of_succ_le hk')
      have hInK := actual_phase_interval run noStops start window k' (Nat.le_of_succ_le hk')
      cases hEv : r.events.get? (first + k') with
      | none =>
        have hStEq : r.stateAt (first + (k' + 1)) = r.stateAt (first + k') := by
          simp [Path.stateAt, hEv]
        rw [hStEq]
        refine ⟨hOldChK, fun hS => ?_⟩
        rcases hWakeK hS with hP | ⟨j, hfj, hjk, u, hE⟩
        · exact Or.inl hP
        · exact Or.inr ⟨j, hfj, by omega, u, hE⟩
      | some ev =>
        rcases ev with ⟨a, u⟩
        have hPost : r.stateAt (first + (k' + 1)) = u := by
          simp [Path.stateAt, hEv]
        have hStep := run.2 _ _ _ hEv
        have hInitOldCh : (node (r.stateAt (first + k')) (G.source e)).epoch < epoch →
            (reset epoch (node (r.stateAt (first + k')) (G.source e))).core.oldChildren e = true := by
          intro hLt
          have hInitSrc : Integrated.node (blockConfig epoch (r.stateAt first)) (G.source e) =
              Integrated.makeInitial G old parents (G.source e) := init (.inl (G.source e))
          have hP0 := pathStates 0 (Nat.zero_le _)
          have hPK := pathStates k' (Nat.le_of_succ_le hk')
          have hImm : ∀ t, (Integrated.node (path.stateAt t) (G.source e)).oldChildren e = true := by
            intro t
            induction t with
            | zero =>
              rw [hP0, Nat.add_zero]; rw [hInitSrc]; simp [Integrated.makeInitial, hPar]
            | succ t' iht =>
              cases hEvP : path.events.get? t' with
              | none => simpa [Path.stateAt, hEvP] using iht
              | some evP =>
                rcases evP with ⟨aP, uP⟩
                have hPP : path.stateAt (t' + 1) = uP := by simp [Path.stateAt, hEvP]
                rw [hPP]
                have hSp := pathRun.2 _ _ _ hEvP
                have hPartP : Participates (Integrated.process G root (blockAt width epoch) old parents (G.source e))
                    (Integrated.node (path.stateAt t') (G.source e)) aP (Integrated.node uP (G.source e)) :=
                  hSp.2 (.inl (G.source e))
                unfold Participates at hPartP; split at hPartP
                · rw [show Integrated.node uP (G.source e) = Integrated.node (path.stateAt t') (G.source e) from hPartP]; exact iht
                · cases aP with
                  | invoke _ x => exact x.elim
                  | stop _ => rcases hPartP with ⟨_, hE⟩; rw [show Integrated.node uP _ = _ from hE]; exact iht
                  | respond _ x => cases x; rcases hPartP with ⟨_, _, _, _, _, _, hE⟩; rw [show Integrated.node uP _ = _ from hE]; exact iht
                  | internal _ c =>
                    cases c with
                    | begin => rcases hPartP with ⟨_, _, _, _, hE⟩; rw [show Integrated.node uP _ = _ from hE]; unfold Integrated.activate; split_ifs <;> exact iht
                    | release => rcases hPartP with ⟨_, _, _, _, _, _, hE⟩; rw [show Integrated.node uP _ = _ from hE]; exact iht
                  | send _ f =>
                    cases f with
                    | acknowledgment => rcases hPartP with ⟨_, _, _, hE⟩; rw [show Integrated.node uP _ = _ from hE]; exact iht
                    | work job =>
                      cases job with
                      | wake _ => rcases hPartP with ⟨_, _, _, _, _, hE⟩; rw [show Integrated.node uP _ = _ from hE]; exact iht
                      | search _ => rcases hPartP with ⟨_, _, _, _, _, hE⟩; rw [show Integrated.node uP _ = _ from hE]; exact iht
                      | register _ => rcases hPartP with ⟨_, _, _, _, _, hE⟩; rw [show Integrated.node uP _ = _ from hE]; exact iht
                  | receive e1 f =>
                    cases f with
                    | acknowledgment => rcases hPartP with ⟨_, hE⟩; rw [show Integrated.node uP _ = _ from hE]; exact iht
                    | work job =>
                      rcases hPartP with ⟨_, hE⟩; rw [show Integrated.node uP _ = _ from hE]
                      unfold Integrated.receiveWork; split_ifs
                      · exact iht
                      · have hEO : ∀ st : Integrated.LocalState Edge,
                            (Integrated.engageOrAck G root (G.source e) e1 st).oldChildren = st.oldChildren := by
                          intro st; unfold Integrated.engageOrAck; split_ifs <;> rfl
                        cases job with
                        | register _ => simp [Integrated.perform, hEO, iht]
                        | search _ => simp [Integrated.perform, hEO, iht]
                        | wake _ =>
                          simp only [Integrated.perform, hEO]
                          split_ifs
                          · unfold Integrated.activate; split_ifs <;> exact iht
                          · exact iht
          have hK := hImm k'
          rw [hPK] at hK
          simpa [Integrated.node, blockConfig, phaseView, hLt] using hK
        by_cases hAct : actor G a = G.source e
        · have hLoc := hAct ▸ actor_step hStep
          rw [hPost]
          cases a with
          | invoke _ x => exact x.elim
          | stop _ =>
            rcases hLoc with ⟨_, hEq⟩; rw [hEq]
            refine ⟨hOldChK, fun hS => ?_⟩
            rcases hWakeK hS with hP | ⟨j, hfj, hjk, v, hE⟩
            · exact Or.inl hP
            · exact Or.inr ⟨j, hfj, by omega, v, hE⟩
          | respond _ _ =>
            rcases hLoc with ⟨_, _, _, _, _, hEq⟩; rw [hEq]
            refine ⟨hOldChK, fun hS => ?_⟩
            rcases hWakeK hS with hP | ⟨j, hfj, hjk, v, hE⟩
            · exact Or.inl hP
            · exact Or.inr ⟨j, hfj, by omega, v, hE⟩
          | internal _ c =>
            cases c with
            | advance =>
              rcases hLoc with ⟨_, hIsRoot, _, _, _, _, _, hEq⟩
              have hEpB := (actual_phase_interval run noStops start window (k' + 1) hk').epochBound (G.source e)
              rw [hPost, hEq, hIsRoot, hInK.rootEpoch] at hEpB; simp [reset] at hEpB
            | finish =>
              rcases hLoc with ⟨_, _, _, _, _, _, _, hEq⟩; rw [hEq]
              refine ⟨hOldChK, fun hS => ?_⟩
              rcases hWakeK hS with hP | ⟨j, hfj, hjk, v, hE⟩
              · exact Or.inl hP
              · exact Or.inr ⟨j, hfj, by omega, v, hE⟩
            | close =>
              rcases hLoc with ⟨_, _, next, hIn, hEq⟩
              rcases hIn with ⟨_, _, _, _, _, _, hN⟩; rw [hEq, hN]
              refine ⟨hOldChK, fun hS => ?_⟩
              rcases hWakeK hS with hP | ⟨j, hfj, hjk, v, hE⟩
              · exact Or.inl hP
              · exact Or.inr ⟨j, hfj, by omega, v, hE⟩
            | block cmd =>
              rcases hLoc with ⟨_, _, next, hIn, hEq⟩
              cases cmd with
              | release =>
                rcases hIn with ⟨_, _, _, _, _, _, hN⟩; rw [hEq, hN]
                refine ⟨hOldChK, fun hS => ?_⟩
                rcases hWakeK hS with hP | ⟨j, hfj, hjk, v, hE⟩
                · exact Or.inl hP
                · exact Or.inr ⟨j, hfj, by omega, v, hE⟩
              | begin =>
                rcases hIn with ⟨_, _, _, hSF, hN⟩; rw [hEq, hN]
                refine ⟨fun hEp => by unfold Integrated.activate; split_ifs <;> exact hOldChK hEp,
                  fun hS => Or.inl (by
                    have hEp : (node (r.stateAt (first + k')) (G.source e)).epoch = epoch := hS.1
                    simp [Integrated.activate, hSF, hOldChK hEp])⟩
          | send e' p =>
            rcases p with ⟨ep, pay⟩
            cases pay with
            | finish =>
              rcases hLoc with ⟨_, _, _, _, _, hEq⟩; rw [hEq]
              refine ⟨hOldChK, fun hS => ?_⟩
              rcases hWakeK hS with hP' | ⟨j, hfj, hjk, v, hE⟩
              · exact Or.inl hP'
              · exact Or.inr ⟨j, hfj, by omega, v, hE⟩
            | ack _ =>
              rcases hLoc with ⟨_, _, _, _, next, hIn, hEq⟩
              rcases hIn with ⟨_, _, _, hN⟩; rw [hEq, hN]
              refine ⟨hOldChK, fun hS => ?_⟩
              rcases hWakeK hS with hP' | ⟨j, hfj, hjk, v, hE⟩
              · exact Or.inl hP'
              · exact Or.inr ⟨j, hfj, by omega, v, hE⟩
            | work job =>
              rcases hLoc with ⟨_, hEpP, _, next, hIn, hEq⟩
              cases job with
              | search _ =>
                rcases hIn with ⟨_, _, _, _, _, hN⟩; rw [hEq, hN]
                refine ⟨hOldChK, fun hS => ?_⟩
                rcases hWakeK hS with hP' | ⟨j, hfj, hjk, v, hE⟩
                · exact Or.inl hP'
                · exact Or.inr ⟨j, hfj, by omega, v, hE⟩
              | register _ =>
                rcases hIn with ⟨_, _, _, _, _, hN⟩; rw [hEq, hN]
                refine ⟨hOldChK, fun hS => ?_⟩
                rcases hWakeK hS with hP' | ⟨j, hfj, hjk, v, hE⟩
                · exact Or.inl hP'
                · exact Or.inr ⟨j, hfj, by omega, v, hE⟩
              | wake tag =>
                rcases hIn with ⟨_, _, _, _, hTag, hN⟩; rw [hEq, hN]
                refine ⟨hOldChK, fun hS => ?_⟩
                by_cases hEqE : e' = e
                · subst e'
                  have hEpEq : (node (r.stateAt (first + k')) (G.source e)).epoch = epoch := hS.1
                  have hEp1 : ep = epoch := hEpP.trans hEpEq
                  have hTag1 : tag = (blockAt width epoch).base := by rw [hTag, hEpEq]
                  subst hEp1; subst hTag1
                  exact Or.inr ⟨first + k', Nat.le_add_right _ _, by omega, u, hEv⟩
                · rcases hWakeK hS with hP' | ⟨j, hfj, hjk, v, hE⟩
                  · exact Or.inl (by simp [Function.update_of_ne (Ne.symm hEqE), hP'])
                  · exact Or.inr ⟨j, hfj, by omega, v, hE⟩
          | receive e' p =>
            rcases hLoc with ⟨_, hEq⟩; rw [hEq]; unfold receivePacket
            by_cases hDis : ((node (r.stateAt (first + k')) (G.source e)).core.stopped ||
                (node (r.stateAt (first + k')) (G.source e)).finished) = true
            · simp only [hDis, ↓reduceIte]
              refine ⟨hOldChK, fun hS => ?_⟩
              rcases hWakeK hS with hP' | ⟨j, hfj, hjk, v, hE⟩
              · exact Or.inl hP'
              · exact Or.inr ⟨j, hfj, by omega, v, hE⟩
            · simp only [hDis, Bool.false_eq_true, ↓reduceIte]
              cases hP : p.payload with
              | finish =>
                split_ifs <;>
                  (refine ⟨hOldChK, fun hS => ?_⟩;
                   rcases hWakeK hS with hP' | ⟨j, hfj, hjk, v, hE⟩;
                   · exact Or.inl hP'
                   · exact Or.inr ⟨j, hfj, by omega, v, hE⟩)
              | ack _ =>
                split_ifs <;>
                  (refine ⟨hOldChK, fun hS => ?_⟩;
                   rcases hWakeK hS with hP' | ⟨j, hfj, hjk, v, hE⟩;
                   · exact Or.inl hP'
                   · exact Or.inr ⟨j, hfj, by omega, v, hE⟩)
              | work job =>
                have hPop : transit (r.stateAt (first + k')) e' = p :: transit u e' := by
                  have physical : Participates (PointToPoint.fifo e' : Automaton (List Packet) (Act Node Edge))
                      (transit (r.stateAt (first + k')) e') (.receive e' p) (transit u e') := hStep.2 (.inr e')
                  simpa [Participates, LabeledFIFO.channel, PointToPoint.port, SerialFIFO.single, SerialFIFO.channel] using physical
                have hEpP : p.epoch = epoch := (hInK.tagged e' p (by rw [hPop]; exact List.mem_cons_self ..)).1
                have hAcceptAux : ∀ (st : Local Edge),
                    st.epoch = epoch → st.core.oldChildren e = true →
                    (acceptWork G root width (G.source e) e' job st).core.oldChildren e = true ∧
                    ((acceptWork G root width (G.source e) e' job st).core.search.started = true →
                      (st.core.search.started = false → (acceptWork G root width (G.source e) e' job st).core.wakePending e = true) ∧
                      (st.core.search.started = true → st.core.wakePending e = true →
                        (acceptWork G root width (G.source e) e' job st).core.wakePending e = true)) := by
                  intro st hEpSt hOC
                  unfold acceptWork Integrated.receiveWork
                  by_cases hStopSt : st.core.stopped = true
                  · simp only [hStopSt, ↓reduceIte]
                    exact ⟨hOC, fun hS => ⟨fun hF => (by rw [hF] at hS; cases hS), fun _ hW => hW⟩⟩
                  · simp only [hStopSt, Bool.false_eq_true, ↓reduceIte]
                    have hEO : ∀ s0 : Integrated.LocalState Edge,
                        (Integrated.engageOrAck G root (G.source e) e' s0).oldChildren = s0.oldChildren ∧
                        (Integrated.engageOrAck G root (G.source e) e' s0).wakePending = s0.wakePending ∧
                        (Integrated.engageOrAck G root (G.source e) e' s0).search = s0.search := by
                      intro s0; unfold Integrated.engageOrAck; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
                    cases job with
                    | register _ =>
                      simp only [Integrated.perform, (hEO _).1, (hEO _).2.1, (hEO _).2.2]
                      exact ⟨hOC, fun hS => ⟨fun hF => (by rw [hF] at hS; cases hS), fun _ hW => hW⟩⟩
                    | search _ =>
                      simp only [Integrated.perform, (hEO _).1, (hEO _).2.1, (hEO _).2.2, DelayedSeed.acceptSearch]
                      exact ⟨hOC, fun hS => ⟨fun hF => (by rw [hF] at hS; cases hS), fun _ hW => hW⟩⟩
                    | wake tag =>
                      simp only [Integrated.perform]
                      split_ifs
                      · unfold Integrated.activate
                        simp only [(hEO _).1, (hEO _).2.1, (hEO _).2.2]
                        split_ifs with hSt0
                        · exact ⟨hOC, fun _ => ⟨fun hF => (by rw [hF] at hSt0; cases hSt0), fun _ hW => hW⟩⟩
                        · exact ⟨hOC, fun _ => ⟨fun _ => hOC, fun hT => (hSt0 hT).elim⟩⟩
                      · simp only [(hEO _).1, (hEO _).2.1, (hEO _).2.2]
                        exact ⟨hOC, fun hS => ⟨fun hF => (by rw [hF] at hS; cases hS), fun _ hW => hW⟩⟩
                by_cases hSame : p.epoch = (node (r.stateAt (first + k')) (G.source e)).epoch
                · simp only [hSame, ↓reduceIte]
                  have hEpK : (node (r.stateAt (first + k')) (G.source e)).epoch = epoch := hSame.symm.trans hEpP
                  have hAA := hAcceptAux (node (r.stateAt (first + k')) (G.source e)) hEpK (hOldChK hEpK)
                  refine ⟨fun _ => hAA.1, fun hS => ?_⟩
                  by_cases hStK : (node (r.stateAt (first + k')) (G.source e)).core.search.started = true
                  · rcases hWakeK ⟨hEpK, hStK⟩ with hP' | ⟨j, hfj, hjk, v, hE⟩
                    · exact Or.inl ((hAA.2 hS.2).2 hStK hP')
                    · exact Or.inr ⟨j, hfj, by omega, v, hE⟩
                  · exact Or.inl ((hAA.2 hS.2).1 (Bool.eq_false_iff.mpr hStK))
                · simp only [hSame, ↓reduceIte]
                  split_ifs with hAdm
                  · have hLt : (node (r.stateAt (first + k')) (G.source e)).epoch < epoch := hEpP ▸ hAdm.1
                    have hAA := hAcceptAux (reset p.epoch (node (r.stateAt (first + k')) (G.source e)))
                      (by simp [reset, hEpP]) (by rw [hEpP]; exact hInitOldCh hLt)
                    refine ⟨fun _ => hAA.1, fun hS => Or.inl ((hAA.2 hS.2).1 (by simp [reset]))⟩
                  · refine ⟨hOldChK, fun hS => ?_⟩
                    rcases hWakeK hS with hP' | ⟨j, hfj, hjk, v, hE⟩
                    · exact Or.inl hP'
                    · exact Or.inr ⟨j, hfj, by omega, v, hE⟩
        · have hO := other_endpoint hStep hAct
          rw [hPost, hO]
          refine ⟨hOldChK, fun hS => ?_⟩
          rcases hWakeK hS with hP' | ⟨j, hfj, hjk, v, hE⟩
          · exact Or.inl hP'
          · exact Or.inr ⟨j, hfj, by omega, v, hE⟩
  exact (hInv m hm).2 hSt

/-- Phase 1 inductive step: every old-tree node `i` with `old i = some d` (`d ≤ b.base`)
reaches `StartedAt i` by `time first + ell + d * (ell + wireD)`. -/
private lemma epoch_old_node_started_by {first length : Nat} {ell wireD : ℝ≥0}
    (run : r.IsExecution (network G root width)) (noStops : NoStops r)
    (clock : r.Admissible (tasks G root width) bound time)
    (start : InBlock G root epoch old parents (r.stateAt first))
    (window : PhaseWindow r root epoch first length)
    (init : (Integrated.network G root (blockAt width epoch) old parents).initial
      (blockConfig epoch (r.stateAt first)))
    (oldExact : ∀ i d, old i = some d ↔ d ≤ (blockAt width epoch).base ∧ i ∈ frontier G root d)
    (oldParents : Integrated.OldParentsCorrect G old parents)
    (posWidth : 0 < width)
    (wire : WireDeliveryCap r time wireD)
    (workCap : ∀ e : Edge, ∃ b, bound ⟨.inl (G.source e), .inl ⟨e, rfl⟩⟩ = some b ∧ b.val ≤ ell)
    (beginCap : ∃ b, bound ⟨.inl root, .inr (.inr (.inr (.inl (.block .begin))))⟩ = some b ∧ b.val ≤ ell) :
    ∀ d i, old i = some d →
      ByCutoff time first length (time first + ell + (d : ℝ≥0) * (ell + wireD))
        (StartedAt r epoch first i) := by
  have oldWithin : ∀ i d, old i = some d → d ≤ (blockAt width epoch).base :=
    fun i d h => ((oldExact i d).mp h).1
  intro d
  induction d with
  | zero =>
    intro i hOld
    have hWalk := ((oldExact i 0).mp hOld).2.1
    cases hWalk
    simpa using epoch_root_started_by run noStops clock start window beginCap
  | succ d ih =>
    intro i hOld
    obtain ⟨e, hPar, hTgt, hOldSrc⟩ := oldParents i d hOld
    have hDlt : d < (blockAt width epoch).base := by
      have hLe := oldWithin i (d + 1) hOld; omega
    have hSrcBy := ih (G.source e) hOldSrc
    rcases hSrcBy with hEnd | ⟨m0, hm0Le, hTime0, hStSrc⟩
    · refine Or.inl (hEnd.trans ?_)
      have h1 : (d : ℝ≥0) ≤ ((d + 1 : Nat) : ℝ≥0) := by exact_mod_cast Nat.le_succ d
      gcongr
    · have hSendExists : ByCutoff time first length
          (time first + ell + (d : ℝ≥0) * (ell + wireD) + ell)
          (fun m => ∃ j, first ≤ j ∧ j < first + m ∧ ∃ u,
            r.events.get? j = some (.send e ⟨epoch, .work (.wake (blockAt width epoch).base)⟩, u)) := by
        rcases wake_pending_or_sent run noStops start window init (hTgt.symm ▸ hPar) hm0Le hStSrc with
          hWP | ⟨j, hfj, hjm, u, hEvJ⟩
        · have hBnd := (epoch_port_traffic_bounds run noStops start window init oldWithin posWidth e).2.1 d hOldSrc hDlt
          obtain ⟨m1, hm01, hm1Le, hTime1, hRes1⟩ :=
            epoch_work_port_empty_by run noStops clock start window init hm0Le e hBnd (workCap e)
          have hTime1Bnd : time (first + m1) ≤ time first + ell + (d : ℝ≥0) * (ell + wireD) + ell := by
            have hSub : ((1 - epochWorkSendsOn r first e m0 : Nat) : ℝ≥0) ≤ 1 := by
              exact_mod_cast Nat.sub_le 1 _
            calc time (first + m1) ≤ time (first + m0) + ((1 - epochWorkSendsOn r first e m0 : Nat) : ℝ≥0) * ell := hTime1
              _ ≤ time (first + m0) + 1 * ell := add_le_add le_rfl (mul_le_mul_of_nonneg_right hSub zero_le)
              _ = time (first + m0) + ell := by simp
              _ ≤ time first + ell + (d : ℝ≥0) * (ell + wireD) + ell := add_le_add hTime0 le_rfl
          rcases hRes1 with rfl | hBuf0
          · exact Or.inl hTime1Bnd
          · have hStSrc1 := startedAt_mono run noStops start window hm01 hm1Le (G.source e) hStSrc
            rcases wake_pending_or_sent run noStops start window init (hTgt.symm ▸ hPar) hm1Le hStSrc1 with
              hWP1 | hSent1
            · exfalso; unfold workBufferLen at hBuf0; simp [hWP1] at hBuf0
            · exact Or.inr ⟨m1, hm1Le, hTime1Bnd, hSent1⟩
        · exact Or.inr ⟨m0, hm0Le, hTime0.trans (le_add_of_nonneg_right zero_le), ⟨j, hfj, hjm, u, hEvJ⟩⟩
      rcases hSendExists with hEnd | ⟨m1, hm1Le, hTime1, j, hfj, hjm1, u, hEvJ⟩
      · refine Or.inl (hEnd.trans ?_)
        have hEq : time first + ell + ((d + 1 : Nat) : ℝ≥0) * (ell + wireD) =
            (time first + ell + (d : ℝ≥0) * (ell + wireD) + ell) + wireD := by push_cast; ring
        rw [hEq]; exact le_add_of_nonneg_right zero_le
      · obtain ⟨jRec, hjLt, v, hEvRec, hTimeRec⟩ := wire e j _ u hEvJ
        have hTimeRecBnd : time (jRec + 1) ≤ time first + ell + ((d + 1 : Nat) : ℝ≥0) * (ell + wireD) := by
          have hTimeJ1 : time (j + 1) ≤ time (first + m1) := clock.mono (by omega)
          calc time (jRec + 1) ≤ time (j + 1) + wireD := hTimeRec
            _ ≤ time (first + m1) + wireD := add_le_add hTimeJ1 le_rfl
            _ ≤ (time first + ell + (d : ℝ≥0) * (ell + wireD) + ell) + wireD := add_le_add hTime1 le_rfl
            _ = time first + ell + ((d + 1 : Nat) : ℝ≥0) * (ell + wireD) := by push_cast; ring
        by_cases hOut : first + length ≤ jRec + 1
        · exact Or.inl ((clock.mono hOut).trans hTimeRecBnd)
        · push Not at hOut
          let m2 := jRec + 1 - first
          have hm2Eq : first + m2 = jRec + 1 := by omega
          have hm2Le : m2 ≤ length := by omega
          have hInJ := actual_phase_interval run noStops start window (jRec - first) (by omega)
          have hIdxJ : first + (jRec - first) = jRec := by omega
          rw [hIdxJ] at hInJ
          have hLoc := actor_step (run.2 jRec (.receive e ⟨epoch, .work (.wake (blockAt width epoch).base)⟩) v hEvRec)
          change localStep G root width (G.target e) (node (r.stateAt jRec) (G.target e))
            (.receive e ⟨epoch, .work (.wake (blockAt width epoch).base)⟩) (node v (G.target e)) at hLoc
          rcases hLoc with ⟨_, hEqV⟩
          rw [hTgt] at hEqV
          have hRunI := hInJ.running i
          have hUnfinI := hInJ.unfinished i
          have hEpBndI := hInJ.epochBound i
          have hPostV : r.stateAt (jRec + 1) = v := by simp [Path.stateAt, hEvRec]
          have hNonroot : i ≠ root := by
            intro hR; rw [hR] at hOld
            exact ((oldExact root (d + 1)).mp hOld).2.2 0 (Nat.zero_lt_succ d) HopWalk.zero
          have hStartedV : (node v i).epoch = epoch ∧ (node v i).core.search.started = true := by
            rw [hEqV]; unfold receivePacket
            simp only [hRunI, hUnfinI, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
            have hES : ∀ st : Integrated.LocalState Edge,
                (Integrated.engageOrAck G root i e st).search = st.search := by
              intro st; unfold Integrated.engageOrAck; split_ifs <;> rfl
            by_cases hSame : epoch = (node (r.stateAt jRec) i).epoch
            · simp only [hSame, ↓reduceIte, acceptWork, Integrated.receiveWork, hRunI, Bool.false_eq_true]
              have hStartPar : (node (r.stateAt jRec) i).startParent = some e := by
                have hSP := hInJ.parents_eq i
                rw [phase_view_current hSame.symm] at hSP
                exact hSP.trans hPar
              simp only [Integrated.perform, ← hSame, hStartPar, and_self, ↓reduceIte, hES, Integrated.activate]
              refine ⟨trivial, ?_⟩
              split_ifs with hSt0
              · exact hSt0
              · rfl
            · have hLt : (node (r.stateAt jRec) i).epoch < epoch := lt_of_le_of_ne hEpBndI (Ne.symm hSame)
              have hDr : localDrained G i (node (r.stateAt jRec) i) := hInJ.dormant i hLt
              simp only [hSame, ↓reduceIte]
              split_ifs with hAdm
              · simp only [acceptWork, Integrated.receiveWork, reset, hRunI, Bool.false_eq_true, ↓reduceIte]
                have hStartPar : (node (r.stateAt jRec) i).core.search.work.parent = some e := by
                  have hSP := hInJ.parents_eq i
                  simp only [phaseView, hLt, ↓reduceIte, reset] at hSP
                  exact hSP.trans hPar
                simp only [Integrated.perform, hStartPar, and_self, ↓reduceIte, hES, Integrated.activate,
                  Bool.false_eq_true]
                exact ⟨trivial, rfl⟩
              · exact (hAdm ⟨hLt, hNonroot, hDr⟩).elim
          exact Or.inr ⟨m2, hm2Le, hm2Eq.symm ▸ hTimeRecBnd,
            by unfold StartedAt; rw [hm2Eq, hPostV]; exact hStartedV⟩

omit [Fintype Node] [Fintype Edge] in
/-- Phase 2 helper: once `G.source e ∈ frontier G root (b.base + k)` has
`(k = 0 → StartedAt) ∧ DistAtLe (b.base + k)` at `m`, either a search frame
`⟨b.base, d''⟩` (`d'' ≤ b.base + k`) was already sent on `e` in `[first, first + m)`,
or `search.work.pending e ≠ []` at `first + m`. -/
private lemma search_pending_or_sent {first length : Nat}
    (run : r.IsExecution (network G root width)) (noStops : NoStops r)
    (start : InBlock G root epoch old parents (r.stateAt first))
    (window : PhaseWindow r root epoch first length)
    (init : (Integrated.network G root (blockAt width epoch) old parents).initial
      (blockConfig epoch (r.stateAt first)))
    (oldExact : ∀ i d, old i = some d ↔ d ≤ (blockAt width epoch).base ∧ i ∈ frontier G root d)
    {e : Edge} {k m : Nat} (hk : k < width) (hm : m ≤ length)
    (hFront : G.source e ∈ frontier G root ((blockAt width epoch).base + k))
    (hReady : (k = 0 → StartedAt r epoch first (G.source e) m) ∧
      DistAtLe r epoch first (G.source e) ((blockAt width epoch).base + k) m) :
    (node (r.stateAt (first + m)) (G.source e)).core.search.work.pending e ≠ [] ∨
    ∃ j, first ≤ j ∧ j < first + m ∧ ∃ d'' u, d'' ≤ (blockAt width epoch).base + k ∧
      r.events.get? j = some (.send e ⟨epoch, .work (.search ⟨(blockAt width epoch).base, d''⟩)⟩, u) := by
  have hLim : (blockAt width epoch).base + k < (blockAt width epoch).limit := by
    simp [blockAt, Block.limit]; omega
  by_cases hPendNe : (node (r.stateAt (first + m)) (G.source e)).core.search.work.pending e ≠ []
  · exact Or.inl hPendNe
  · push Not at hPendNe
    have hInv : ∀ t ≤ length,
        ((k = 0 → StartedAt r epoch first (G.source e) t) ∧
          DistAtLe r epoch first (G.source e) ((blockAt width epoch).base + k) t) →
        (∃ fr ∈ (node (r.stateAt (first + t)) (G.source e)).core.search.work.pending e,
            fr.base = (blockAt width epoch).base ∧ fr.distance ≤ (blockAt width epoch).base + k) ∨
        (∃ j, first ≤ j ∧ j < first + t ∧ ∃ d'' u, d'' ≤ (blockAt width epoch).base + k ∧
            r.events.get? j = some (.send e ⟨epoch, .work (.search ⟨(blockAt width epoch).base, d''⟩)⟩, u)) := by
      intro t
      induction t with
      | zero =>
        intro _ hR0
        unfold StartedAt DistAtLe at hR0
        simp only [Nat.add_zero] at hR0
        have hInitSrc : Integrated.node (blockConfig epoch (r.stateAt first)) (G.source e) =
            Integrated.makeInitial G old parents (G.source e) := init (.inl (G.source e))
        have hEq : (node (r.stateAt first) (G.source e)).core =
            Integrated.makeInitial G old parents (G.source e) := by
          simpa [Integrated.node, blockConfig, phase_view_current hR0.2.1] using hInitSrc
        by_cases hk0 : k = 0
        · have hSt0 := hR0.1 hk0
          have hSF : (node (r.stateAt first) (G.source e)).core.search.started = false := by rw [hEq]; rfl
          rw [hSF] at hSt0; exact absurd hSt0.2 (by simp)
        · rcases hR0.2.2 with ⟨d0, hD0, _⟩
          rw [hEq] at hD0
          simp only [Integrated.makeInitial] at hD0
          have hEx := (oldExact (G.source e) d0).mp hD0
          exact absurd hEx.2.1 (hFront.2 d0 (by omega))
      | succ t' ih =>
        intro ht' hR1
        unfold StartedAt DistAtLe at hR1
        have hInT := actual_phase_interval run noStops start window t' (Nat.le_of_succ_le ht')
        cases hEv : r.events.get? (first + t') with
        | none =>
          have hStEq : r.stateAt (first + (t' + 1)) = r.stateAt (first + t') := by
            simp [Path.stateAt, hEv]
          rw [hStEq] at hR1 ⊢
          rcases ih (Nat.le_of_succ_le ht') hR1 with hM | ⟨j, hfj, hjt, d'', u, hd'', hE⟩
          · exact Or.inl hM
          · exact Or.inr ⟨j, hfj, by omega, d'', u, hd'', hE⟩
        | some ev =>
          rcases ev with ⟨a, u⟩
          have hPost : r.stateAt (first + (t' + 1)) = u := by
            simp [Path.stateAt, hEv]
          have hStep := run.2 _ _ _ hEv
          have liftIH : ((k = 0 → (node (r.stateAt (first + t')) (G.source e)).epoch = epoch ∧
                (node (r.stateAt (first + t')) (G.source e)).core.search.started = true) ∧
              (node (r.stateAt (first + t')) (G.source e)).epoch = epoch ∧
                ∃ d', (node (r.stateAt (first + t')) (G.source e)).core.search.work.distance = some d' ∧
                  d' ≤ (blockAt width epoch).base + k) →
              (∃ fr ∈ (node (r.stateAt (first + t')) (G.source e)).core.search.work.pending e,
                fr.base = (blockAt width epoch).base ∧ fr.distance ≤ (blockAt width epoch).base + k) ∨
              (∃ j, first ≤ j ∧ j < first + (t' + 1) ∧ ∃ d'' u, d'' ≤ (blockAt width epoch).base + k ∧
                r.events.get? j = some (.send e ⟨epoch, .work (.search ⟨(blockAt width epoch).base, d''⟩)⟩, u)) := by
            intro hRT
            rcases ih (Nat.le_of_succ_le ht') hRT with hM | ⟨j, hfj, hjt, d'', v, hd'', hE⟩
            · exact Or.inl hM
            · exact Or.inr ⟨j, hfj, by omega, d'', v, hd'', hE⟩
          by_cases hAct : actor G a = G.source e
          · have hLoc := hAct ▸ actor_step hStep
            rw [hPost] at hR1 ⊢
            cases a with
            | invoke _ x => exact x.elim
            | stop _ =>
              rcases hLoc with ⟨_, hEq⟩; rw [hEq] at hR1 ⊢
              exact liftIH hR1
            | respond _ _ =>
              rcases hLoc with ⟨_, _, _, _, _, hEq⟩; rw [hEq] at hR1 ⊢
              exact liftIH hR1
            | internal _ c =>
              cases c with
              | advance =>
                rcases hLoc with ⟨_, hIsRoot, _, _, _, _, _, hEq⟩
                have hEpB := (actual_phase_interval run noStops start window (t' + 1) ht').epochBound (G.source e)
                rw [hPost, hEq, hIsRoot, hInT.rootEpoch] at hEpB; simp [reset] at hEpB
              | finish =>
                rcases hLoc with ⟨_, _, _, _, _, _, _, hEq⟩; rw [hEq] at hR1 ⊢
                exact liftIH hR1
              | close =>
                rcases hLoc with ⟨_, _, next, hIn, hEq⟩
                rcases hIn with ⟨_, _, _, _, _, _, hN⟩; rw [hEq, hN] at hR1 ⊢
                exact liftIH hR1
              | block cmd =>
                rcases hLoc with ⟨_, _, next, hIn, hEq⟩
                cases cmd with
                | release =>
                  rcases hIn with ⟨_, _, _, _, _, _, hN⟩; rw [hEq, hN] at hR1 ⊢
                  exact liftIH hR1
                | begin =>
                  rcases hIn with ⟨_, _, _, hSF, hN⟩; rw [hEq, hN] at hR1 ⊢
                  by_cases hk0 : k = 0
                  · subst hk0
                    have hEpT : (node (r.stateAt (first + t')) (G.source e)).epoch = epoch := hR1.2.1
                    have hSD : (node (r.stateAt (first + t')) (G.source e)).startDepth = some (blockAt width epoch).base := by
                      have hD := hInT.depths (G.source e)
                      rw [phase_view_current hEpT] at hD
                      exact hD.trans ((oldExact _ _).mpr ⟨le_rfl, by simpa using hFront⟩)
                    refine Or.inl ⟨⟨(blockAt width epoch).base, (blockAt width epoch).base⟩, ?_, rfl, Nat.le_add_right _ _⟩
                    have hLim0 : (blockAt width epoch).base < (blockAt width epoch).limit := by simpa using hLim
                    simp only [Integrated.activate, hSF, Bool.false_eq_true, ↓reduceIte,
                      DelayedSeed.activate, DelayedSeed.project, hEpT, hSD, decide_true,
                      and_self, HybridBFS.advertise, hLim0]
                    exact List.mem_append_right _ (List.mem_singleton_self _)
                  · -- `k > 0`: `begin` preserves `distance`, so `DistAtLe` held before `begin`!
                    have hKeep : (Integrated.activate G (blockAt width (node (r.stateAt (first + t')) (G.source e)).epoch)
                        (fun _ => (node (r.stateAt (first + t')) (G.source e)).startDepth) (G.source e)
                        (node (r.stateAt (first + t')) (G.source e)).core).search.work.distance =
                        (node (r.stateAt (first + t')) (G.source e)).core.search.work.distance := by
                      unfold Integrated.activate DelayedSeed.activate DelayedSeed.project; split_ifs <;> rfl
                    have hRT : (k = 0 → (node (r.stateAt (first + t')) (G.source e)).epoch = epoch ∧
                          (node (r.stateAt (first + t')) (G.source e)).core.search.started = true) ∧
                        (node (r.stateAt (first + t')) (G.source e)).epoch = epoch ∧
                          ∃ d', (node (r.stateAt (first + t')) (G.source e)).core.search.work.distance = some d' ∧
                            d' ≤ (blockAt width epoch).base + k :=
                      ⟨fun h => (hk0 h).elim, hR1.2.1, by rcases hR1.2.2 with ⟨d0, hD0, hd0⟩; rw [hKeep] at hD0; exact ⟨d0, hD0, hd0⟩⟩
                    rcases liftIH hRT with ⟨fr, hMem, hFr⟩ | hSent
                    · refine Or.inl ⟨fr, ?_, hFr⟩
                      unfold Integrated.activate DelayedSeed.activate DelayedSeed.project HybridBFS.advertise
                      split_ifs <;> (try dsimp only) <;> (try split_ifs) <;> first | exact hMem | exact List.mem_append_left _ hMem
                    · exact Or.inr hSent
            | send e' p =>
              rcases p with ⟨ep, pay⟩
              cases pay with
              | finish =>
                rcases hLoc with ⟨_, _, _, _, _, hEq⟩; rw [hEq] at hR1 ⊢; exact liftIH hR1
              | ack _ =>
                rcases hLoc with ⟨_, _, _, _, next, hIn, hEq⟩
                rcases hIn with ⟨_, _, _, hN⟩; rw [hEq, hN] at hR1 ⊢; exact liftIH hR1
              | work job =>
                rcases hLoc with ⟨_, hEpP, _, next, hIn, hEq⟩
                cases job with
                | wake _ =>
                  rcases hIn with ⟨_, _, _, _, _, hN⟩; rw [hEq, hN] at hR1 ⊢; exact liftIH hR1
                | register _ =>
                  rcases hIn with ⟨_, _, _, _, _, hN⟩; rw [hEq, hN] at hR1 ⊢; exact liftIH hR1
                | search fr0 =>
                  rcases hIn with ⟨_, _, _, tl, hHd, hN⟩; rw [hEq, hN] at hR1 ⊢
                  rcases liftIH hR1 with ⟨fr, hMem, hBaseF, hDistF⟩ | hSent
                  · by_cases hEqE : e' = e
                    · subst e'
                      rw [hHd] at hMem
                      rcases List.mem_cons.mp hMem with rfl | hTl
                      · have hEp1 : ep = epoch := hEpP.trans hR1.2.1
                        subst hEp1
                        cases fr with | mk fBase fDist =>
                        simp only at hBaseF hDistF; subst hBaseF
                        exact Or.inr ⟨first + t', Nat.le_add_right _ _, by omega, fDist, u, hDistF, hEv⟩
                      · exact Or.inl ⟨fr, by simpa [Function.update_self] using hTl, hBaseF, hDistF⟩
                    · exact Or.inl ⟨fr, by simpa [Function.update_of_ne (Ne.symm hEqE)] using hMem, hBaseF, hDistF⟩
                  · exact Or.inr hSent
            | receive e' p =>
              rcases hLoc with ⟨_, hEq⟩; rw [hEq] at hR1 ⊢
              unfold receivePacket at hR1 ⊢
              by_cases hDis : ((node (r.stateAt (first + t')) (G.source e)).core.stopped ||
                  (node (r.stateAt (first + t')) (G.source e)).finished) = true
              · simp only [hDis, ↓reduceIte] at hR1 ⊢; exact liftIH hR1
              · simp only [hDis, Bool.false_eq_true, ↓reduceIte] at hR1 ⊢
                rcases p with ⟨ep, pay⟩
                cases pay with
                | finish =>
                  split_ifs at hR1 ⊢ <;> simpa [finishHere] using liftIH (by simpa [finishHere] using hR1)
                | ack _ =>
                  split_ifs at hR1 ⊢ <;> exact liftIH hR1
                | work job =>
                  have hPop : transit (r.stateAt (first + t')) e' = ⟨ep, .work job⟩ :: transit u e' := by
                    have physical : Participates (PointToPoint.fifo e' : Automaton (List Packet) (Act Node Edge))
                        (transit (r.stateAt (first + t')) e') (.receive e' ⟨ep, .work job⟩) (transit u e') := hStep.2 (.inr e')
                    simpa [Participates, LabeledFIFO.channel, PointToPoint.port, SerialFIFO.single, SerialFIFO.channel] using physical
                  have hEpP : ep = epoch := (hInT.tagged e' ⟨ep, .work job⟩ (by rw [hPop]; exact List.mem_cons_self ..)).1
                  have hAcceptStep : ∀ (st : Local Edge),
                      st.epoch = epoch → st.startDepth = old (G.source e) →
                      st.core.stopped = false →
                      ((k = 0 → (acceptWork G root width (G.source e) e' job st).core.search.started = true) ∧
                        ∃ d', (acceptWork G root width (G.source e) e' job st).core.search.work.distance = some d' ∧
                          d' ≤ (blockAt width epoch).base + k) →
                      (∃ fr ∈ (acceptWork G root width (G.source e) e' job st).core.search.work.pending e,
                          fr.base = (blockAt width epoch).base ∧ fr.distance ≤ (blockAt width epoch).base + k) ∨
                      (((k = 0 → st.core.search.started = true) ∧
                        ∃ d', st.core.search.work.distance = some d' ∧ d' ≤ (blockAt width epoch).base + k) ∧
                        ∀ fr ∈ st.core.search.work.pending e,
                          fr ∈ (acceptWork G root width (G.source e) e' job st).core.search.work.pending e) := by
                    intro st hEpSt hSDSt hRunSt hPostR
                    unfold acceptWork Integrated.receiveWork at hPostR ⊢
                    simp only [hRunSt, Bool.false_eq_true, ↓reduceIte] at hPostR ⊢
                    have hES : ∀ s0 : Integrated.LocalState Edge,
                        (Integrated.engageOrAck G root (G.source e) e' s0).search = s0.search := by
                      intro s0; unfold Integrated.engageOrAck; split_ifs <;> rfl
                    cases job with
                    | register _ =>
                      simp only [Integrated.perform, hES] at hPostR ⊢
                      exact Or.inr ⟨hPostR, fun _ h => h⟩
                    | wake tag =>
                      simp only [Integrated.perform, hES] at hPostR ⊢
                      split_ifs at hPostR ⊢
                      · by_cases hWasSt : st.core.search.started = true
                        · simp only [Integrated.activate, hWasSt, ↓reduceIte] at hPostR ⊢
                          exact Or.inr ⟨hPostR, fun _ h => h⟩
                        · have hSF : st.core.search.started = false := Bool.eq_false_iff.mpr hWasSt
                          by_cases hk0 : k = 0
                          · subst hk0
                            have hOldBase : old (G.source e) = some (blockAt width epoch).base :=
                              (oldExact _ _).mpr ⟨le_rfl, by simpa using hFront⟩
                            have hLim0 : (blockAt width epoch).base < (blockAt width epoch).limit := by simpa using hLim
                            refine Or.inl ⟨⟨(blockAt width epoch).base, (blockAt width epoch).base⟩, ?_, rfl, Nat.le_add_right _ _⟩
                            simp only [Integrated.activate, hSF, Bool.false_eq_true, ↓reduceIte,
                              DelayedSeed.activate, DelayedSeed.project, hEpSt, hSDSt, hOldBase,
                              decide_true, and_self, HybridBFS.advertise, hLim0]
                            exact List.mem_append_right _ (List.mem_singleton_self _)
                          · simp only [Integrated.activate, hSF, Bool.false_eq_true, ↓reduceIte,
                              DelayedSeed.activate, DelayedSeed.project] at hPostR ⊢
                            refine Or.inr ⟨⟨fun h => (hk0 h).elim, ?_⟩, ?_⟩
                            · rcases hPostR.2 with ⟨d', hD', hd'⟩
                              split_ifs at hD' <;> exact ⟨d', hD', hd'⟩
                            · intro fr hM
                              unfold HybridBFS.advertise
                              split_ifs <;> (try dsimp only) <;> (try split_ifs) <;> first | exact hM | exact List.mem_append_left _ hM
                      · exact Or.inr ⟨hPostR, fun _ h => h⟩
                    | search fr0 =>
                      simp only [Integrated.perform, hES] at hPostR ⊢
                      unfold DelayedSeed.acceptSearch HybridBFS.receive at hPostR ⊢
                      dsimp only at hPostR ⊢
                      split_ifs at hPostR ⊢ with hAcc
                      · rcases hPostR.2 with ⟨d', hD', hd'⟩
                        cases Option.some.inj hD'
                        have hLtLim : fr0.distance + 1 < (blockAt width epoch).limit := by omega
                        refine Or.inl ⟨⟨(blockAt width epoch).base, fr0.distance + 1⟩, ?_, rfl, hd'⟩
                        simp only [hEpSt, HybridBFS.advertise, hLtLim, and_self, ↓reduceIte]
                        exact List.mem_append_right _ (List.mem_singleton_self _)
                      · exact Or.inr ⟨hPostR, fun _ h => h⟩
                  by_cases hSame : ep = (node (r.stateAt (first + t')) (G.source e)).epoch
                  · simp only [hSame, ↓reduceIte] at hR1 ⊢
                    have hEpT : (node (r.stateAt (first + t')) (G.source e)).epoch = epoch := hSame.symm.trans hEpP
                    have hSDT : (node (r.stateAt (first + t')) (G.source e)).startDepth = old (G.source e) := by
                      have hD := hInT.depths (G.source e); rw [phase_view_current hEpT] at hD; exact hD
                    rcases hAcceptStep (node (r.stateAt (first + t')) (G.source e)) hEpT hSDT
                        (hInT.running (G.source e)) ⟨fun h => (hR1.1 h).2, hR1.2.2⟩ with
                      hNow | ⟨hPrev, hMonoP⟩
                    · exact Or.inl hNow
                    · rcases liftIH ⟨fun h => ⟨hEpT, hPrev.1 h⟩, hEpT, hPrev.2⟩ with ⟨fr, hM, hF⟩ | hSent
                      · exact Or.inl ⟨fr, hMonoP fr hM, hF⟩
                      · exact Or.inr hSent
                  · simp only [hSame, ↓reduceIte] at hR1 ⊢
                    split_ifs at hR1 ⊢ with hAdm
                    · have hLt : (node (r.stateAt (first + t')) (G.source e)).epoch < epoch := hEpP ▸ hAdm.1
                      have hSDT : (reset ep (node (r.stateAt (first + t')) (G.source e))).startDepth = old (G.source e) := by
                        have hD := hInT.depths (G.source e)
                        simp only [phaseView, hLt, ↓reduceIte] at hD
                        rw [hEpP]; exact hD
                      rcases hAcceptStep (reset ep (node (r.stateAt (first + t')) (G.source e)))
                          (by simp [reset, hEpP]) hSDT (by simp [reset, hInT.running (G.source e)])
                          ⟨fun h => (hR1.1 h).2, hR1.2.2⟩ with
                        hNow | ⟨hPrev, _⟩
                      · exact Or.inl hNow
                      · by_cases hk0 : k = 0
                        · exact absurd (hPrev.1 hk0) (by simp [reset])
                        · rcases hPrev.2 with ⟨d0, hD0, _⟩
                          have hOldD0 : old (G.source e) = some d0 := by
                            have hD := hInT.depths (G.source e)
                            simp only [phaseView, hLt, ↓reduceIte, reset] at hD hD0
                            exact hD.symm.trans hD0
                          exact absurd ((oldExact _ _).mp hOldD0).2.1 (hFront.2 d0 (by have := ((oldExact _ _).mp hOldD0).1; omega))
                    · exact liftIH hR1
          · have hO := other_endpoint hStep hAct
            rw [hPost, hO] at hR1 ⊢
            exact liftIH hR1
    rcases hInv m hm hReady with ⟨fr, hMem, _⟩ | hSent
    · rw [hPendNe] at hMem; cases hMem
    · exact Or.inr hSent

/-- Phase 2 inductive step: for every `k ≤ width` and every `i ∈ frontier G root (b.base + k)`,
`DistAtLe i (b.base + k)` holds by `T_wake + k * ((2 * width + 1) * ell + wireD)`. -/
private lemma epoch_frontier_dist_by {first length H_old : Nat} {ell wireD : ℝ≥0}
    (run : r.IsExecution (network G root width)) (noStops : NoStops r)
    (clock : r.Admissible (tasks G root width) bound time)
    (start : InBlock G root epoch old parents (r.stateAt first))
    (window : PhaseWindow r root epoch first length)
    (init : (Integrated.network G root (blockAt width epoch) old parents).initial
      (blockConfig epoch (r.stateAt first)))
    (oldExact : ∀ i d, old i = some d ↔ d ≤ (blockAt width epoch).base ∧ i ∈ frontier G root d)
    (oldParents : Integrated.OldParentsCorrect G old parents)
    (oldBounded : ∀ i d, old i = some d → d ≤ H_old)
    (posWidth : 0 < width)
    (wire : WireDeliveryCap r time wireD)
    (workCap : ∀ e : Edge, ∃ b, bound ⟨.inl (G.source e), .inl ⟨e, rfl⟩⟩ = some b ∧ b.val ≤ ell)
    (beginCap : ∃ b, bound ⟨.inl root, .inr (.inr (.inr (.inl (.block .begin))))⟩ = some b ∧ b.val ≤ ell) :
    let T_wake := time first + ell + (H_old : ℝ≥0) * (ell + wireD)
    ∀ k ≤ width, ∀ i, i ∈ frontier G root ((blockAt width epoch).base + k) →
      ByCutoff time first length
        (T_wake + (k : ℝ≥0) * (((2 * width + 1 : Nat) : ℝ≥0) * ell + wireD))
        (fun m => (k = 0 → StartedAt r epoch first i m) ∧
          DistAtLe r epoch first i ((blockAt width epoch).base + k) m) := by
  have oldWithin : ∀ i d, old i = some d → d ≤ (blockAt width epoch).base :=
    fun i d h => ((oldExact i d).mp h).1
  intro T_wake k
  induction k with
  | zero =>
    intro _ i hFront
    have hOld : old i = some (blockAt width epoch).base := (oldExact i _).mpr ⟨le_rfl, by simpa using hFront⟩
    have hLeH : (blockAt width epoch).base ≤ H_old := oldBounded i _ hOld
    have hStBy := epoch_old_node_started_by run noStops clock start window init oldExact oldParents
      posWidth wire workCap beginCap (blockAt width epoch).base i hOld
    have hTimeLe : time first + ell + ((blockAt width epoch).base : ℝ≥0) * (ell + wireD) ≤ T_wake := by
      dsimp only [T_wake]; gcongr
    have hRes := byCutoff_mono_time (show time first + ell + ((blockAt width epoch).base : ℝ≥0) * (ell + wireD) ≤
        T_wake + ((0 : Nat) : ℝ≥0) * (((2 * width + 1 : Nat) : ℝ≥0) * ell + wireD) by simpa using hTimeLe) hStBy
    refine byCutoff_imp (fun m hm hSt => ⟨fun _ => hSt, hSt.1, (blockAt width epoch).base, ?_, le_rfl⟩) hRes
    -- Old node distance is preserved as `some b.base`:
    obtain ⟨path, pathRun, _, pathStates, _⟩ := actual_phase_execution run noStops start window init
    have hCoreEq : Integrated.node (path.stateAt m) i = (node (r.stateAt (first + m)) i).core := by
      rw [pathStates m hm]; simp [Integrated.node, blockConfig, phase_view_current hSt.1]
    have hOldDist : ∀ t, (Integrated.node (path.stateAt t) i).search.work.distance = some (blockAt width epoch).base := by
      intro t
      induction t with
      | zero =>
        rw [pathStates 0 (Nat.zero_le _), Nat.add_zero]
        rw [show Integrated.node (blockConfig epoch (r.stateAt first)) i = Integrated.makeInitial G old parents i from init (.inl i)]
        simp [Integrated.makeInitial, hOld]
      | succ t' iht =>
        cases hEvP : path.events.get? t' with
        | none => simpa [Path.stateAt, hEvP] using iht
        | some evP =>
          rcases evP with ⟨aP, uP⟩
          have hPP : path.stateAt (t' + 1) = uP := by simp [Path.stateAt, hEvP]
          rw [hPP]
          have hPartP : Participates (Integrated.process G root (blockAt width epoch) old parents i)
              (Integrated.node (path.stateAt t') i) aP (Integrated.node uP i) :=
            (pathRun.2 _ _ _ hEvP).2 (.inl i)
          unfold Participates at hPartP; split at hPartP
          · rw [show Integrated.node uP i = Integrated.node (path.stateAt t') i from hPartP]; exact iht
          · cases aP with
            | invoke _ x => exact x.elim
            | stop _ => rcases hPartP with ⟨_, hE⟩; rw [show Integrated.node uP i = _ from hE]; exact iht
            | respond _ x => cases x; rcases hPartP with ⟨_, _, _, _, _, _, hE⟩; rw [show Integrated.node uP i = _ from hE]; exact iht
            | internal _ c =>
              cases c with
              | begin =>
                rcases hPartP with ⟨_, _, _, _, hE⟩; rw [show Integrated.node uP i = _ from hE]
                unfold Integrated.activate DelayedSeed.activate DelayedSeed.project; split_ifs <;> exact iht
              | release => rcases hPartP with ⟨_, _, _, _, _, _, hE⟩; rw [show Integrated.node uP i = _ from hE]; exact iht
            | send _ f =>
              cases f with
              | acknowledgment => rcases hPartP with ⟨_, _, _, hE⟩; rw [show Integrated.node uP i = _ from hE]; exact iht
              | work job =>
                cases job with
                | wake _ => rcases hPartP with ⟨_, _, _, _, _, hE⟩; rw [show Integrated.node uP i = _ from hE]; exact iht
                | search _ => rcases hPartP with ⟨_, _, _, _, _, hE⟩; rw [show Integrated.node uP i = _ from hE]; exact iht
                | register _ => rcases hPartP with ⟨_, _, _, _, _, hE⟩; rw [show Integrated.node uP i = _ from hE]; exact iht
            | receive e' f =>
              cases f with
              | acknowledgment => rcases hPartP with ⟨_, hE⟩; rw [show Integrated.node uP i = _ from hE]; exact iht
              | work job =>
                rcases hPartP with ⟨_, hE⟩; rw [show Integrated.node uP i = _ from hE]
                unfold Integrated.receiveWork; split_ifs
                · exact iht
                · have hES : ∀ st : Integrated.LocalState Edge,
                      (Integrated.engageOrAck G root i e' st).search = st.search := by
                    intro st; unfold Integrated.engageOrAck; split_ifs <;> rfl
                  cases job with
                  | register _ => simp [Integrated.perform, hES, iht]
                  | wake _ =>
                    simp only [Integrated.perform]
                    split_ifs
                    · unfold Integrated.activate DelayedSeed.activate DelayedSeed.project
                      simp only [hES]; split_ifs <;> exact iht
                    · simp [hES, iht]
                  | search fr =>
                    simp only [Integrated.perform, hES, DelayedSeed.acceptSearch]
                    rw [HybridBFS.settled_distance_unchanged i (blockAt width epoch) e' fr _ iht le_rfl]
                    exact iht
    have hM := hOldDist m
    rw [hCoreEq] at hM; exact hM
  | succ k' ih =>
    intro hkSucc i hFront
    have hkLt : k' < width := Nat.lt_of_succ_le hkSucc
    -- Extract predecessor edge `e` with `G.target e = i` and `G.source e ∈ frontier G root (b.base + k')`:
    have hWalk : HopWalk G root i ((blockAt width epoch).base + k' + 1) := by
      simpa [Nat.add_assoc] using hFront.1
    cases hWalk with
    | extend hPrevWalk =>
      rename_i e
      have hSrcFront : G.source e ∈ frontier G root ((blockAt width epoch).base + k') := by
        refine ⟨hPrevWalk, fun d' hd' hW' => ?_⟩
        exact hFront.2 (d' + 1) (by omega) (.extend (e := e) hW')
      have hSrcBy := ih (Nat.le_of_succ_le hkSucc) (G.source e) hSrcFront
      rcases hSrcBy with hEnd | ⟨m0, hm0Le, hTime0, hSrcReady⟩
      · refine Or.inl (hEnd.trans ?_)
        have h1 : (k' : ℝ≥0) ≤ ((k' + 1 : Nat) : ℝ≥0) := by exact_mod_cast Nat.le_succ k'
        gcongr
      · have hSendBy : ByCutoff time first length
            (T_wake + (k' : ℝ≥0) * (((2 * width + 1 : Nat) : ℝ≥0) * ell + wireD) +
              ((2 * width + 1 : Nat) : ℝ≥0) * ell)
            (fun m => ∃ j, first ≤ j ∧ j < first + m ∧ ∃ d'' u, d'' ≤ (blockAt width epoch).base + k' ∧
              r.events.get? j = some (.send e ⟨epoch, .work (.search ⟨(blockAt width epoch).base, d''⟩)⟩, u)) := by
          rcases search_pending_or_sent run noStops start window init oldExact hkLt hm0Le hSrcFront hSrcReady with
            hPend | hSent
          · have hBnd := (epoch_port_traffic_bounds run noStops start window init oldWithin posWidth e).1
            obtain ⟨m1, hm01, hm1Le, hTime1, hRes1⟩ :=
              epoch_work_port_empty_by run noStops clock start window init hm0Le e hBnd (workCap e)
            have hTime1Bnd : time (first + m1) ≤
                T_wake + (k' : ℝ≥0) * (((2 * width + 1 : Nat) : ℝ≥0) * ell + wireD) +
                  ((2 * width + 1 : Nat) : ℝ≥0) * ell := by
              have hSub : ((2 * width + 1 - epochWorkSendsOn r first e m0 : Nat) : ℝ≥0) ≤
                  ((2 * width + 1 : Nat) : ℝ≥0) := by exact_mod_cast Nat.sub_le (2 * width + 1) _
              calc time (first + m1)
                  ≤ time (first + m0) + ((2 * width + 1 - epochWorkSendsOn r first e m0 : Nat) : ℝ≥0) * ell := hTime1
                _ ≤ time (first + m0) + ((2 * width + 1 : Nat) : ℝ≥0) * ell :=
                    add_le_add le_rfl (mul_le_mul_of_nonneg_right hSub zero_le)
                _ ≤ T_wake + (k' : ℝ≥0) * (((2 * width + 1 : Nat) : ℝ≥0) * ell + wireD) +
                    ((2 * width + 1 : Nat) : ℝ≥0) * ell := add_le_add hTime0 le_rfl
            rcases hRes1 with rfl | hBuf0
            · exact Or.inl hTime1Bnd
            · have hSrcReady1 : (k' = 0 → StartedAt r epoch first (G.source e) m1) ∧
                  DistAtLe r epoch first (G.source e) ((blockAt width epoch).base + k') m1 :=
                ⟨fun h => startedAt_mono run noStops start window hm01 hm1Le _ (hSrcReady.1 h),
                  distAtLe_mono run noStops start window hm01 hm1Le _ _ hSrcReady.2⟩
              rcases search_pending_or_sent run noStops start window init oldExact hkLt hm1Le hSrcFront hSrcReady1 with
                hPend1 | hSent1
              · exfalso; unfold workBufferLen at hBuf0
                have hLen0 : ((node (r.stateAt (first + m1)) (G.source e)).core.search.work.pending e).length = 0 := by omega
                exact hPend1 (List.eq_nil_of_length_eq_zero hLen0)
              · exact Or.inr ⟨m1, hm1Le, hTime1Bnd, hSent1⟩
          · exact Or.inr ⟨m0, hm0Le, hTime0.trans (le_add_of_nonneg_right (by positivity)), hSent⟩
        rcases hSendBy with hEnd | ⟨m1, hm1Le, hTime1, j, hfj, hjm1, d'', u, hd'', hEvJ⟩
        · refine Or.inl (hEnd.trans ?_)
          have hEq : T_wake + ((k' + 1 : Nat) : ℝ≥0) * (((2 * width + 1 : Nat) : ℝ≥0) * ell + wireD) =
              (T_wake + (k' : ℝ≥0) * (((2 * width + 1 : Nat) : ℝ≥0) * ell + wireD) +
                ((2 * width + 1 : Nat) : ℝ≥0) * ell) + wireD := by push_cast; ring
          rw [hEq]; exact le_add_of_nonneg_right zero_le
        · obtain ⟨jRec, hjLt, v, hEvRec, hTimeRec⟩ := wire e j _ u hEvJ
          have hTimeRecBnd : time (jRec + 1) ≤
              T_wake + ((k' + 1 : Nat) : ℝ≥0) * (((2 * width + 1 : Nat) : ℝ≥0) * ell + wireD) := by
            have hTimeJ1 : time (j + 1) ≤ time (first + m1) := clock.mono (by omega)
            calc time (jRec + 1) ≤ time (j + 1) + wireD := hTimeRec
              _ ≤ time (first + m1) + wireD := add_le_add hTimeJ1 le_rfl
              _ ≤ (T_wake + (k' : ℝ≥0) * (((2 * width + 1 : Nat) : ℝ≥0) * ell + wireD) +
                    ((2 * width + 1 : Nat) : ℝ≥0) * ell) + wireD := add_le_add hTime1 le_rfl
              _ = T_wake + ((k' + 1 : Nat) : ℝ≥0) * (((2 * width + 1 : Nat) : ℝ≥0) * ell + wireD) := by
                  push_cast; ring
          by_cases hOut : first + length ≤ jRec + 1
          · exact Or.inl ((clock.mono hOut).trans hTimeRecBnd)
          · push Not at hOut
            let m2 := jRec + 1 - first
            have hm2Eq : first + m2 = jRec + 1 := by omega
            have hm2Le : m2 ≤ length := by omega
            have hInJ := actual_phase_interval run noStops start window (jRec - first) (by omega)
            have hIdxJ : first + (jRec - first) = jRec := by omega
            have hLoc := actor_step (run.2 jRec (.receive e ⟨epoch, .work (.search ⟨(blockAt width epoch).base, d''⟩)⟩) v hEvRec)
            change localStep G root width (G.target e) (node (r.stateAt jRec) (G.target e))
              (.receive e ⟨epoch, .work (.search ⟨(blockAt width epoch).base, d''⟩)⟩) (node v (G.target e)) at hLoc
            rcases hLoc with ⟨_, hEqV⟩
            have hRunT := hIdxJ ▸ hInJ.running (G.target e)
            have hUnfinT := hIdxJ ▸ hInJ.unfinished (G.target e)
            have hEpBndT := hIdxJ ▸ hInJ.epochBound (G.target e)
            have hPostV : r.stateAt (jRec + 1) = v := by simp [Path.stateAt, hEvRec]
            have hNonroot : G.target e ≠ root := by
              intro hR; rw [hR] at hFront
              exact hFront.2 0 (by omega) HopWalk.zero
            have hD''Gt : (blockAt width epoch).base < d'' + 1 := by
              -- `G.source e ∈ frontier G root (base + k')`, wait: could `d'' < base`?
              -- By `hFront` (`G.target e ∈ frontier G root (base + k' + 1)`), any walk to `G.source e` has length ≥ `base + k'`,
              -- AND by `integrated_distance_sound`? Even simpler: `d''` was sent in `⟨base, d''⟩`, so `base ≤ d''`!
              -- Wait: `HybridBFS.receive` checks `b.base < d'' + 1`. Let's verify `b.base ≤ d''` directly from `hEvJ`:
              -- If `d'' < b.base`, `d'' + 1 ≤ b.base < b.base + k' + 1`, wait: `G.target e` has walk `d'' + 1`?
              -- Actually we only need `d'' ≥ b.base`, which is true because `advertise` only advertises `b.base` or `> b.base`!
              -- Let's prove `hAcc` cleanly: if `d'' < b.base`? We know `d'' ≥ b.base` from `hSrcFront` + `integrated_distance_sound`!
              -- Wait: we have `oldExact` and `parentsOnlyOld`? We don't even need `parentsOnlyOld` to know `HopWalk G root (G.source e) d''`!
              -- Actually `HybridBFS.receive` only accepts `d'' + 1 > b.base`, and `advertise` only emits `b.base` or accepted `d'' + 1 > b.base`, so every `search` frame in `Integrated` has `b.base ≤ fr.distance`!
              have hBaseLe : ∀ (path : Path (Integrated.Config Node Edge) (Integrated.Act Node Edge)),
                  path.IsExecution (Integrated.network G root (blockAt width epoch) old parents) →
                  ∀ t e0 fr0,
                    (fr0 ∈ (Integrated.node (path.stateAt t) (G.source e0)).search.work.pending e0 → (blockAt width epoch).base ≤ fr0.distance) ∧
                    (Integrated.Frame.work (.search fr0) ∈ Integrated.transit (path.stateAt t) e0 → (blockAt width epoch).base ≤ fr0.distance) := by
                intro path pathRun t
                induction t with
                | zero =>
                  intro e0 fr0
                  refine ⟨fun h => ?_, fun h => ?_⟩
                  · rw [show Integrated.node (path.stateAt 0) (G.source e0) = _ from pathRun.1 (.inl _)] at h
                    simp [Integrated.makeInitial] at h
                  · rw [show Integrated.transit (path.stateAt 0) e0 = [] from pathRun.1 (.inr e0)] at h; cases h
                | succ t' iht =>
                  intro e0 fr0
                  cases hEvP : path.events.get? t' with
                  | none =>
                    have hSt : path.stateAt (t' + 1) = path.stateAt t' := by simp [Path.stateAt, hEvP]
                    rw [hSt]; exact iht e0 fr0
                  | some evP =>
                    rcases evP with ⟨aP, uP⟩
                    have hPP : path.stateAt (t' + 1) = uP := by simp [Path.stateAt, hEvP]
                    rw [hPP]
                    have hSp := pathRun.2 _ _ _ hEvP
                    have hPendKeep : ∀ fr1 ∈ (Integrated.node uP (G.source e0)).search.work.pending e0,
                        (blockAt width epoch).base ≤ fr1.distance := by
                      intro fr1 hMem
                      have hPartP : Participates (Integrated.process G root (blockAt width epoch) old parents (G.source e0))
                          (Integrated.node (path.stateAt t') (G.source e0)) aP (Integrated.node uP (G.source e0)) :=
                        hSp.2 (.inl (G.source e0))
                      unfold Participates at hPartP; split at hPartP
                      · rw [show Integrated.node uP _ = _ from hPartP] at hMem; exact (iht e0 fr1).1 hMem
                      · cases aP with
                        | invoke _ x => exact x.elim
                        | stop _ => rcases hPartP with ⟨_, hE⟩; rw [show Integrated.node uP _ = _ from hE] at hMem; exact (iht e0 fr1).1 hMem
                        | respond _ x => cases x; rcases hPartP with ⟨_, _, _, _, _, _, hE⟩; rw [show Integrated.node uP _ = _ from hE] at hMem; exact (iht e0 fr1).1 hMem
                        | internal _ c =>
                          cases c with
                          | release => rcases hPartP with ⟨_, _, _, _, _, _, hE⟩; rw [show Integrated.node uP _ = _ from hE] at hMem; exact (iht e0 fr1).1 hMem
                          | begin =>
                            rcases hPartP with ⟨_, _, _, _, hE⟩; rw [show Integrated.node uP _ = _ from hE] at hMem
                            unfold Integrated.activate DelayedSeed.activate DelayedSeed.project HybridBFS.advertise at hMem
                            split_ifs at hMem <;> (try dsimp only at hMem) <;> (try split_ifs at hMem) <;>
                              first
                              | exact (iht e0 fr1).1 hMem
                              | (rcases List.mem_append.mp hMem with hO | hN
                                 · exact (iht e0 fr1).1 hO
                                 · simp at hN; subst hN; exact le_rfl)
                        | send e1 f1 =>
                          cases f1 with
                          | acknowledgment => rcases hPartP with ⟨_, _, _, hE⟩; rw [show Integrated.node uP _ = _ from hE] at hMem; exact (iht e0 fr1).1 hMem
                          | work job =>
                            cases job with
                            | wake _ => rcases hPartP with ⟨_, _, _, _, _, hE⟩; rw [show Integrated.node uP _ = _ from hE] at hMem; exact (iht e0 fr1).1 hMem
                            | register _ => rcases hPartP with ⟨_, _, _, _, _, hE⟩; rw [show Integrated.node uP _ = _ from hE] at hMem; exact (iht e0 fr1).1 hMem
                            | search _ =>
                              rcases hPartP with ⟨_, _, _, tl, hHd, hE⟩; rw [show Integrated.node uP _ = _ from hE] at hMem
                              by_cases hEE : e0 = e1
                              · subst hEE; simp only [Function.update_self] at hMem
                                exact (iht e0 fr1).1 (by rw [hHd]; exact List.mem_cons_of_mem _ hMem)
                              · simp only [Function.update_of_ne hEE] at hMem; exact (iht e0 fr1).1 hMem
                        | receive e1 f1 =>
                          cases f1 with
                          | acknowledgment => rcases hPartP with ⟨_, hE⟩; rw [show Integrated.node uP _ = _ from hE] at hMem; exact (iht e0 fr1).1 hMem
                          | work job =>
                            rcases hPartP with ⟨_, hE⟩; rw [show Integrated.node uP _ = _ from hE] at hMem
                            unfold Integrated.receiveWork at hMem
                            split_ifs at hMem
                            · exact (iht e0 fr1).1 hMem
                            · have hES : ∀ st : Integrated.LocalState Edge,
                                  (Integrated.engageOrAck G root (G.source e0) e1 st).search = st.search := by
                                intro st; unfold Integrated.engageOrAck; split_ifs <;> rfl
                              cases job with
                              | register _ => simp only [Integrated.perform, hES] at hMem; exact (iht e0 fr1).1 hMem
                              | wake _ =>
                                simp only [Integrated.perform] at hMem
                                split_ifs at hMem
                                · unfold Integrated.activate DelayedSeed.activate DelayedSeed.project HybridBFS.advertise at hMem
                                  simp only [hES] at hMem
                                  split_ifs at hMem <;> (try dsimp only at hMem) <;> (try split_ifs at hMem) <;>
                                    first
                                    | exact (iht e0 fr1).1 hMem
                                    | (rcases List.mem_append.mp hMem with hO | hN
                                       · exact (iht e0 fr1).1 hO
                                       · simp at hN; subst hN; exact le_rfl)
                                · simp only [hES] at hMem; exact (iht e0 fr1).1 hMem
                              | search frS =>
                                simp only [Integrated.perform, hES, DelayedSeed.acceptSearch, HybridBFS.receive] at hMem
                                split_ifs at hMem with hAcc
                                · simp only [HybridBFS.advertise] at hMem
                                  split_ifs at hMem
                                  · rcases List.mem_append.mp hMem with hO | hN
                                    · exact (iht e0 fr1).1 hO
                                    · simp at hN; subst hN
                                      have hLt1 : (blockAt width epoch).base < frS.distance + 1 := hAcc.2.1
                                      exact Nat.le_of_lt hLt1
                                  · exact (iht e0 fr1).1 hMem
                                · exact (iht e0 fr1).1 hMem
                    refine ⟨hPendKeep fr0, fun hMemW => ?_⟩
                    have hPartW : Participates (PointToPoint.fifo e0 : Automaton (List Integrated.Frame) (Integrated.Act Node Edge))
                        (Integrated.transit (path.stateAt t') e0) aP (Integrated.transit uP e0) := hSp.2 (.inr e0)
                    cases aP with
                    | invoke _ x => exact x.elim
                    | internal _ _ | respond _ _ | stop _ =>
                      have hEqW : Integrated.transit uP e0 = Integrated.transit (path.stateAt t') e0 := by
                        simpa [Participates, LabeledFIFO.channel, PointToPoint.port] using hPartW
                      rw [hEqW] at hMemW; exact (iht e0 fr0).2 hMemW
                    | send e1 f1 =>
                      by_cases hEE : e1 = e0
                      · subst e1
                        have hApp : Integrated.transit uP e0 = Integrated.transit (path.stateAt t') e0 ++ [f1] := by
                          simpa [Participates, LabeledFIFO.channel, PointToPoint.port, SerialFIFO.single, SerialFIFO.channel] using hPartW
                        rw [hApp] at hMemW
                        rcases List.mem_append.mp hMemW with hO | hN
                        · exact (iht e0 fr0).2 hO
                        · simp only [List.mem_singleton] at hN; subst hN
                          have hPartS : Participates (Integrated.process G root (blockAt width epoch) old parents (G.source e0))
                              (Integrated.node (path.stateAt t') (G.source e0)) (.send e0 (.work (.search fr0))) (Integrated.node uP (G.source e0)) :=
                            hSp.2 (.inl (G.source e0))
                          simp only [Participates, Integrated.process, PointToPoint.role, PointToPoint.control, ↓reduceIte] at hPartS
                          rcases hPartS with ⟨_, _, _, tl, hHd, _⟩
                          exact (iht e0 fr0).1 (by rw [hHd]; exact List.mem_cons_self ..)
                      · have hEqW : Integrated.transit uP e0 = Integrated.transit (path.stateAt t') e0 := by
                          simpa [Participates, LabeledFIFO.channel, PointToPoint.port, hEE] using hPartW
                        rw [hEqW] at hMemW; exact (iht e0 fr0).2 hMemW
                    | receive e1 f1 =>
                      by_cases hEE : e1 = e0
                      · subst e1
                        have hPop : Integrated.transit (path.stateAt t') e0 = f1 :: Integrated.transit uP e0 := by
                          simpa [Participates, LabeledFIFO.channel, PointToPoint.port, SerialFIFO.single, SerialFIFO.channel] using hPartW
                        exact (iht e0 fr0).2 (by rw [hPop]; exact List.mem_cons_of_mem _ hMemW)
                      · have hEqW : Integrated.transit uP e0 = Integrated.transit (path.stateAt t') e0 := by
                          simpa [Participates, LabeledFIFO.channel, PointToPoint.port, hEE] using hPartW
                        rw [hEqW] at hMemW; exact (iht e0 fr0).2 hMemW
              obtain ⟨path, pathRun, _, pathStates, _⟩ := actual_phase_execution run noStops start window init
              have hInTr : Integrated.Frame.work (.search ⟨(blockAt width epoch).base, d''⟩) ∈
                  Integrated.transit (path.stateAt (jRec - first)) e := by
                rw [pathStates (jRec - first) (by omega)]
                change Integrated.Frame.work (.search ⟨(blockAt width epoch).base, d''⟩) ∈
                  (transit (r.stateAt (first + (jRec - first))) e).filterMap (fun p => blockFrame p.payload)
                rw [hIdxJ]
                have hPop : transit (r.stateAt jRec) e =
                    ⟨epoch, .work (.search ⟨(blockAt width epoch).base, d''⟩)⟩ :: transit v e := by
                  have physical : Participates (PointToPoint.fifo e : Automaton (List Packet) (Act Node Edge))
                      (transit (r.stateAt jRec) e) (.receive e ⟨epoch, .work (.search ⟨(blockAt width epoch).base, d''⟩)⟩) (transit v e) :=
                    (run.2 jRec _ v hEvRec).2 (.inr e)
                  simpa [Participates, LabeledFIFO.channel, PointToPoint.port, SerialFIFO.single, SerialFIFO.channel] using physical
                rw [hPop]; exact List.mem_cons_self ..
              have hGe := (hBaseLe path pathRun (jRec - first) e ⟨(blockAt width epoch).base, d''⟩).2 hInTr
              simp only at hGe; omega
            have hD''Lim : d'' + 1 ≤ (blockAt width epoch).limit := by
              simp only [blockAt, Block.limit] at hd'' ⊢; omega
            have hDistV : (node v (G.target e)).epoch = epoch ∧
                ∃ d', (node v (G.target e)).core.search.work.distance = some d' ∧
                  d' ≤ (blockAt width epoch).base + (k' + 1) := by
              rw [hEqV]; unfold receivePacket
              simp only [hRunT, hUnfinT, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
              have hSearchRes : ∀ (st : Local Edge),
                  st.epoch = epoch → st.core.stopped = false →
                  ∃ d', (acceptWork G root width (G.target e) e (.search ⟨(blockAt width epoch).base, d''⟩) st).core.search.work.distance = some d' ∧
                    d' ≤ (blockAt width epoch).base + (k' + 1) := by
                intro st hEpSt hRunSt
                unfold acceptWork Integrated.receiveWork
                have hES : ∀ s0 : Integrated.LocalState Edge,
                    (Integrated.engageOrAck G root (G.target e) e s0).search = s0.search := by
                  intro s0; unfold Integrated.engageOrAck; split_ifs <;> rfl
                simp only [hRunSt, Bool.false_eq_true, ↓reduceIte, hES, Integrated.perform]
                unfold DelayedSeed.acceptSearch HybridBFS.receive
                dsimp only
                rw [hEpSt]
                by_cases hBet : HybridBFS.Better (d'' + 1) st.core.search.work.distance
                · simp only [hD''Gt, hD''Lim, hBet, and_self, ↓reduceIte]
                  exact ⟨d'' + 1, rfl, by omega⟩
                · simp only [hD''Gt, hD''Lim, hBet, and_false, ↓reduceIte]
                  cases hD0 : st.core.search.work.distance with
                  | none => simp [HybridBFS.Better, hD0] at hBet
                  | some d0 =>
                    rw [hD0] at hBet; simp only [HybridBFS.Better] at hBet
                    exact ⟨d0, rfl, by omega⟩
              rw [hIdxJ] at hInJ
              by_cases hSame : epoch = (node (r.stateAt jRec) (G.target e)).epoch
              · simp only [hSame, ↓reduceIte]
                have hRes := hSearchRes (node (r.stateAt jRec) (G.target e)) hSame.symm hRunT
                rw [hSame] at hRes
                exact ⟨by simp [acceptWork, ← hSame], hRes⟩
              · have hLt : (node (r.stateAt jRec) (G.target e)).epoch < epoch := lt_of_le_of_ne hEpBndT (Ne.symm hSame)
                have hDr : localDrained G (G.target e) (node (r.stateAt jRec) (G.target e)) :=
                  hInJ.dormant (G.target e) hLt
                simp only [hSame, ↓reduceIte]
                split_ifs with hAdm
                · exact ⟨by simp [acceptWork, reset], hSearchRes _ (by simp [reset]) (by simp [reset, hRunT])⟩
                · exact (hAdm ⟨hLt, hNonroot, hDr⟩).elim
            exact Or.inr ⟨m2, hm2Le, hm2Eq.symm ▸ hTimeRecBnd,
              ⟨fun h => (Nat.succ_ne_zero k' h).elim, by unfold DistAtLe; rw [hm2Eq, hPostV]; exact hDistV⟩⟩

/-- Combined Phase 1 + Phase 2 settled state: all old-tree nodes have started,
and all nodes in `frontier G root d` (`d ≤ b.limit`) have `DistAtLe i d`. -/
private def AllBlockDistancesSettled (G : Wiring Node Edge) (root : Node) (width epoch : Nat)
    (old : Node → Option Nat) (r : Path (Config Node Edge) (Act Node Edge)) (first m : Nat) : Prop :=
  (∀ i d, old i = some d → StartedAt r epoch first i m) ∧
  (∀ i d, d ≤ (blockAt width epoch).limit → i ∈ frontier G root d → DistAtLe r epoch first i d m)

omit [Fintype Node] [Fintype Edge] in
private lemma allBlockDistancesSettled_mono {first length m1 m2 : Nat}
    (run : r.IsExecution (network G root width)) (noStops : NoStops r)
    (start : InBlock G root epoch old parents (r.stateAt first))
    (window : PhaseWindow r root epoch first length)
    (h12 : m1 ≤ m2) (h2 : m2 ≤ length)
    (h : AllBlockDistancesSettled G root width epoch old r first m1) :
    AllBlockDistancesSettled G root width epoch old r first m2 :=
  ⟨fun i d hO => startedAt_mono run noStops start window h12 h2 i (h.1 i d hO),
   fun i d hL hF => distAtLe_mono run noStops start window h12 h2 i d (h.2 i d hL hF)⟩

/-- Phase 1 + Phase 2 combined deadline:
`T_search = time first + (ell + H_old * (ell + wireD)) + width * ((2 * width + 1) * ell + wireD)`. -/
private lemma epoch_all_block_distances_settled_by {first length H_old : Nat} {ell wireD : ℝ≥0}
    (run : r.IsExecution (network G root width)) (noStops : NoStops r)
    (clock : r.Admissible (tasks G root width) bound time)
    (start : InBlock G root epoch old parents (r.stateAt first))
    (window : PhaseWindow r root epoch first length)
    (init : (Integrated.network G root (blockAt width epoch) old parents).initial
      (blockConfig epoch (r.stateAt first)))
    (oldExact : ∀ i d, old i = some d ↔ d ≤ (blockAt width epoch).base ∧ i ∈ frontier G root d)
    (oldParents : Integrated.OldParentsCorrect G old parents)
    (oldBounded : ∀ i d, old i = some d → d ≤ H_old)
    (posWidth : 0 < width)
    (wire : WireDeliveryCap r time wireD)
    (workCap : ∀ e : Edge, ∃ b, bound ⟨.inl (G.source e), .inl ⟨e, rfl⟩⟩ = some b ∧ b.val ≤ ell)
    (beginCap : ∃ b, bound ⟨.inl root, .inr (.inr (.inr (.inl (.block .begin))))⟩ = some b ∧ b.val ≤ ell) :
    let T_search := (time first + ell + (H_old : ℝ≥0) * (ell + wireD)) +
      (width : ℝ≥0) * (((2 * width + 1 : Nat) : ℝ≥0) * ell + wireD)
    ByCutoff time first length T_search (AllBlockDistancesSettled G root width epoch old r first) := by
  intro T_search
  have hBase : time first ≤ T_search := by
    dsimp only [T_search]
    exact (le_add_of_nonneg_right zero_le).trans
      ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
  -- Combine per-node monotone property over `i : Node`:
  have hNode : ∀ i : Node, ByCutoff time first length T_search
      (fun m => (∀ d, old i = some d → StartedAt r epoch first i m) ∧
        (∀ d, d ≤ (blockAt width epoch).limit → i ∈ frontier G root d → DistAtLe r epoch first i d m)) := by
    intro i
    by_cases hOldEx : ∃ d, old i = some d
    · obtain ⟨d, hOld⟩ := hOldEx
      have hLeH : d ≤ H_old := oldBounded i d hOld
      have hStBy := epoch_old_node_started_by run noStops clock start window init oldExact oldParents
        posWidth wire workCap beginCap d i hOld
      have hTLe : time first + ell + (d : ℝ≥0) * (ell + wireD) ≤ T_search := by
        dsimp only [T_search]
        have h1 : time first + ell + (d : ℝ≥0) * (ell + wireD) ≤ time first + ell + (H_old : ℝ≥0) * (ell + wireD) := by gcongr
        exact h1.trans (le_add_of_nonneg_right (by positivity))
      refine byCutoff_imp (fun m hm hSt => ?_) (byCutoff_mono_time hTLe hStBy)
      refine ⟨fun d' hO' => by rw [hOld] at hO'; cases Option.some.inj hO'; exact hSt, ?_⟩
      intro d' _ hFr'
      have hEx := (oldExact i d).mp hOld
      have hEqD : d = d' := by
        by_contra hNe
        rcases lt_or_gt_of_ne hNe with hLt | hGt
        · exact hFr'.2 d hLt hEx.2.1
        · exact hEx.2.2 d' hGt hFr'.1
      subst hEqD
      -- Old node distance is preserved as `some d`:
      obtain ⟨path, pathRun, _, pathStates, _⟩ := actual_phase_execution run noStops start window init
      have hCoreEq : Integrated.node (path.stateAt m) i = (node (r.stateAt (first + m)) i).core := by
        rw [pathStates m hm]; simp [Integrated.node, blockConfig, phase_view_current hSt.1]
      have hOldDist : ∀ t, (Integrated.node (path.stateAt t) i).search.work.distance = some d := by
        intro t
        induction t with
        | zero =>
          rw [pathStates 0 (Nat.zero_le _), Nat.add_zero]
          rw [show Integrated.node (blockConfig epoch (r.stateAt first)) i = Integrated.makeInitial G old parents i from init (.inl i)]
          simp [Integrated.makeInitial, hOld]
        | succ t' iht =>
          cases hEvP : path.events.get? t' with
          | none => simpa [Path.stateAt, hEvP] using iht
          | some evP =>
            rcases evP with ⟨aP, uP⟩
            have hPP : path.stateAt (t' + 1) = uP := by simp [Path.stateAt, hEvP]
            rw [hPP]
            have hPartP : Participates (Integrated.process G root (blockAt width epoch) old parents i)
                (Integrated.node (path.stateAt t') i) aP (Integrated.node uP i) :=
              (pathRun.2 _ _ _ hEvP).2 (.inl i)
            unfold Participates at hPartP; split at hPartP
            · rw [show Integrated.node uP i = Integrated.node (path.stateAt t') i from hPartP]; exact iht
            · cases aP with
              | invoke _ x => exact x.elim
              | stop _ => rcases hPartP with ⟨_, hE⟩; rw [show Integrated.node uP i = _ from hE]; exact iht
              | respond _ x => cases x; rcases hPartP with ⟨_, _, _, _, _, _, hE⟩; rw [show Integrated.node uP i = _ from hE]; exact iht
              | internal _ c =>
                cases c with
                | begin =>
                  rcases hPartP with ⟨_, _, _, _, hE⟩; rw [show Integrated.node uP i = _ from hE]
                  unfold Integrated.activate DelayedSeed.activate DelayedSeed.project; split_ifs <;> exact iht
                | release => rcases hPartP with ⟨_, _, _, _, _, _, hE⟩; rw [show Integrated.node uP i = _ from hE]; exact iht
              | send _ f =>
                cases f with
                | acknowledgment => rcases hPartP with ⟨_, _, _, hE⟩; rw [show Integrated.node uP i = _ from hE]; exact iht
                | work job =>
                  cases job with
                  | wake _ => rcases hPartP with ⟨_, _, _, _, _, hE⟩; rw [show Integrated.node uP i = _ from hE]; exact iht
                  | search _ => rcases hPartP with ⟨_, _, _, _, _, hE⟩; rw [show Integrated.node uP i = _ from hE]; exact iht
                  | register _ => rcases hPartP with ⟨_, _, _, _, _, hE⟩; rw [show Integrated.node uP i = _ from hE]; exact iht
              | receive e' f =>
                cases f with
                | acknowledgment => rcases hPartP with ⟨_, hE⟩; rw [show Integrated.node uP i = _ from hE]; exact iht
                | work job =>
                  rcases hPartP with ⟨_, hE⟩; rw [show Integrated.node uP i = _ from hE]
                  unfold Integrated.receiveWork; split_ifs
                  · exact iht
                  · have hES : ∀ st : Integrated.LocalState Edge,
                        (Integrated.engageOrAck G root i e' st).search = st.search := by
                      intro st; unfold Integrated.engageOrAck; split_ifs <;> rfl
                    cases job with
                    | register _ => simp [Integrated.perform, hES, iht]
                    | wake _ =>
                      simp only [Integrated.perform]
                      split_ifs
                      · unfold Integrated.activate DelayedSeed.activate DelayedSeed.project
                        simp only [hES]; split_ifs <;> exact iht
                      · simp [hES, iht]
                    | search fr =>
                      simp only [Integrated.perform, hES, DelayedSeed.acceptSearch]
                      rw [HybridBFS.settled_distance_unchanged i (blockAt width epoch) e' fr _ iht hEx.1]
                      exact iht
      exact ⟨hSt.1, d, by rw [← hCoreEq]; exact hOldDist m, le_rfl⟩
    · push Not at hOldEx
      by_cases hNewEx : ∃ d, d ≤ (blockAt width epoch).limit ∧ i ∈ frontier G root d
      · obtain ⟨d, hdLim, hFr⟩ := hNewEx
        have hGtBase : (blockAt width epoch).base < d := by
          by_contra hLe; push Not at hLe
          exact hOldEx d ((oldExact i d).mpr ⟨hLe, hFr⟩)
        let k := d - (blockAt width epoch).base
        have hkLe : k ≤ width := by
          have hL : d ≤ (blockAt width epoch).base + width := by simpa [Block.limit, blockAt] using hdLim
          dsimp only [k]; omega
        have hEqD : (blockAt width epoch).base + k = d := by omega
        have hFrBy := epoch_frontier_dist_by run noStops clock start window init oldExact oldParents
          oldBounded posWidth wire workCap beginCap k hkLe i (hEqD.symm ▸ hFr)
        have hTLe : (time first + ell + (H_old : ℝ≥0) * (ell + wireD)) +
            (k : ℝ≥0) * (((2 * width + 1 : Nat) : ℝ≥0) * ell + wireD) ≤ T_search := by
          dsimp only [T_search]; gcongr
        refine byCutoff_imp (fun m hm hRes => ?_) (byCutoff_mono_time hTLe hFrBy)
        refine ⟨fun d' hO' => (hOldEx d' hO').elim, fun d' _ hFr' => ?_⟩
        have hEqD' : d = d' := by
          by_contra hNe
          rcases lt_or_gt_of_ne hNe with hLt | hGt
          · exact hFr'.2 d hLt hFr.1
          · exact hFr.2 d' hGt hFr'.1
        subst hEqD'; exact hEqD ▸ hRes.2
      · push Not at hNewEx
        exact Or.inr ⟨0, Nat.zero_le _, by simpa using hBase,
          ⟨fun d hO => (hOldEx d hO).elim, fun d hL hF => (hNewEx d hL hF).elim⟩⟩
  have hAll := byCutoff_forall_monotone hBase
    (fun i m => (∀ d, old i = some d → StartedAt r epoch first i m) ∧
      (∀ d, d ≤ (blockAt width epoch).limit → i ∈ frontier G root d → DistAtLe r epoch first i d m))
    (fun i m1 m2 h12 h2 h => ⟨fun d hO => startedAt_mono run noStops start window h12 h2 i (h.1 d hO),
      fun d hL hF => distAtLe_mono run noStops start window h12 h2 i d (h.2 d hL hF)⟩)
    hNode
  exact byCutoff_imp (fun m _ h => ⟨fun i d hO => (h i).1 d hO, fun i d hL hF => (h i).2 d hL hF⟩) hAll

omit [Fintype Node] [Fintype Edge] in
/-- After `AllBlockDistancesSettled m0`, no node ever generates new `.work` items:
`workBufferLen` on every edge `e` is monotonically non-increasing for `m ∈ [m0, length]`. -/
private lemma workBufferLen_nonincreasing_after_settled {first length m0 m1 m2 : Nat}
    (run : r.IsExecution (network G root width)) (noStops : NoStops r)
    (start : InBlock G root epoch old parents (r.stateAt first))
    (window : PhaseWindow r root epoch first length)
    (init : (Integrated.network G root (blockAt width epoch) old parents).initial
      (blockConfig epoch (r.stateAt first)))
    (oldExact : ∀ i d, old i = some d ↔ d ≤ (blockAt width epoch).base ∧ i ∈ frontier G root d)
    (parentsOnlyOld : ∀ i, old i = none → parents i = none)
    (hSet : AllBlockDistancesSettled G root width epoch old r first m0)
    (h01 : m0 ≤ m1) (h12 : m1 ≤ m2) (h2 : m2 ≤ length) (e : Edge) :
    workBufferLen (node (r.stateAt (first + m2)) (G.source e)) e ≤
      workBufferLen (node (r.stateAt (first + m1)) (G.source e)) e := by
  obtain ⟨path, pathRun, _, pathStates, _⟩ := actual_phase_execution run noStops start window init
  induction m2, h12 using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    have hK := ih (Nat.le_of_succ_le h2)
    have hSetK := allBlockDistancesSettled_mono run noStops start window (h01.trans hk) (Nat.le_of_succ_le h2) hSet
    have hInK := actual_phase_interval run noStops start window k (Nat.le_of_succ_le h2)
    cases hEv : r.events.get? (first + k) with
    | none =>
      have hSt : r.stateAt (first + (k + 1)) = r.stateAt (first + k) := by
        simp [Path.stateAt, hEv]
      rw [hSt]; exact hK
    | some ev =>
      rcases ev with ⟨a, u⟩
      have hPost : r.stateAt (first + (k + 1)) = u := by
        simp [Path.stateAt, hEv]
      have hStep := run.2 _ _ _ hEv
      rw [hPost]
      by_cases hAct : actor G a = G.source e
      · have hLoc := hAct ▸ actor_step hStep
        let i := G.source e
        have hStepLe : workBufferLen (node u i) e ≤ workBufferLen (node (r.stateAt (first + k)) i) e := by
          cases a with
          | invoke _ x => exact x.elim
          | stop _ => rcases hLoc with ⟨_, hEq⟩; rw [hEq]; exact le_rfl
          | respond _ _ => rcases hLoc with ⟨_, _, _, _, _, hEq⟩; rw [hEq]; exact le_rfl
          | internal _ c =>
            cases c with
            | advance =>
              rcases hLoc with ⟨_, hIsRoot, _, _, _, _, _, hEq⟩
              have hEpB := (actual_phase_interval run noStops start window (k + 1) h2).epochBound i
              rw [hPost, hEq, hIsRoot, hInK.rootEpoch] at hEpB; simp [reset] at hEpB
            | finish => rcases hLoc with ⟨_, _, _, _, _, _, _, hEq⟩; rw [hEq]; exact le_rfl
            | close =>
              rcases hLoc with ⟨_, _, next, hIn, hEq⟩
              rcases hIn with ⟨_, _, _, _, _, _, hN⟩; rw [hEq, hN]; exact le_rfl
            | block cmd =>
              rcases hLoc with ⟨_, _, next, hIn, hEq⟩
              cases cmd with
              | release =>
                rcases hIn with ⟨_, _, _, _, _, _, hN⟩; rw [hEq, hN]; exact le_rfl
              | begin =>
                rcases hIn with ⟨_, hIsRoot, _, hSF, _⟩
                have hRootOld : old root = some 0 := (oldExact root 0).mpr ⟨Nat.zero_le _, HopWalk.zero, fun _ h => (Nat.not_lt_zero _ h).elim⟩
                have hStR := hSetK.1 root 0 hRootOld
                rw [hIsRoot] at hSF; unfold StartedAt at hStR; rw [hSF] at hStR; exact absurd hStR.2 (by simp)
          | send e' p =>
            rcases p with ⟨_, pay⟩
            cases pay with
            | finish => rcases hLoc with ⟨_, _, _, _, _, hEq⟩; rw [hEq]; exact le_rfl
            | ack _ =>
              rcases hLoc with ⟨_, _, _, _, next, hIn, hEq⟩
              rcases hIn with ⟨_, _, _, hN⟩; rw [hEq, hN]; exact le_rfl
            | work job =>
              rcases hLoc with ⟨_, _, _, next, hIn, hEq⟩
              cases job with
              | wake _ =>
                rcases hIn with ⟨_, _, _, _, _, hN⟩; rw [hEq, hN]
                unfold workBufferLen
                by_cases hEE : e' = e
                · subst e'; simp only [Function.update_self, Bool.false_eq_true, ↓reduceIte]; dsimp only [i]; omega
                · simp only [Function.update_of_ne (Ne.symm hEE)]; exact le_rfl
              | search _ =>
                rcases hIn with ⟨_, _, _, tl, hHd, hN⟩; rw [hEq, hN]
                unfold workBufferLen
                by_cases hEE : e' = e
                · subst e'; simp only [Function.update_self]; dsimp only [i] at hHd ⊢; rw [hHd, List.length_cons]; omega
                · simp only [Function.update_of_ne (Ne.symm hEE)]; exact le_rfl
              | register _ =>
                rcases hIn with ⟨_, _, _, tl, hHd, hN⟩; rw [hEq, hN]
                unfold workBufferLen
                by_cases hEE : e' = e
                · subst e'; simp only [Function.update_self]; dsimp only [i] at hHd ⊢; rw [hHd, List.length_cons]; omega
                · simp only [Function.update_of_ne (Ne.symm hEE)]; exact le_rfl
          | receive e' p =>
            rcases hLoc with ⟨hTgtE, hEq⟩; rw [hEq]; unfold receivePacket
            by_cases hDis : ((node (r.stateAt (first + k)) (G.source e)).core.stopped ||
                (node (r.stateAt (first + k)) (G.source e)).finished) = true
            · simp only [hDis, ↓reduceIte]; exact le_rfl
            · have hDisF : ((node (r.stateAt (first + k)) (G.source e)).core.stopped ||
                  (node (r.stateAt (first + k)) (G.source e)).finished) = false := Bool.eq_false_iff.mpr hDis
              simp only [hDisF, Bool.false_eq_true, ↓reduceIte]
              rcases p with ⟨ep, pay⟩
              cases pay with
              | finish => split_ifs <;> (simp only [workBufferLen, finishHere]; exact le_rfl)
              | ack _ => split_ifs <;> (simp only [workBufferLen]; exact le_rfl)
              | work job =>
                have hPop : transit (r.stateAt (first + k)) e' = ⟨ep, .work job⟩ :: transit u e' := by
                  have physical : Participates (PointToPoint.fifo e' : Automaton (List Packet) (Act Node Edge))
                      (transit (r.stateAt (first + k)) e') (.receive e' ⟨ep, .work job⟩) (transit u e') := hStep.2 (.inr e')
                  simpa [Participates, LabeledFIFO.channel, PointToPoint.port, SerialFIFO.single, SerialFIFO.channel] using physical
                have hEpP : ep = epoch := (hInK.tagged e' ⟨ep, .work job⟩ (by rw [hPop]; exact List.mem_cons_self ..)).1
                have hNoInc : ∀ (st : Local Edge),
                    st.epoch = epoch → st.startParent = parents i → st.core.stopped = false →
                    (∀ d, old i = some d → st.core.search.started = true) →
                    (∀ d, d ≤ (blockAt width epoch).limit → i ∈ frontier G root d →
                      ∃ d', st.core.search.work.distance = some d' ∧ d' ≤ d) →
                    workBufferLen (acceptWork G root width i e' job st) e ≤ workBufferLen st e := by
                  intro st hEpSt hSPSt hRunSt hOldSt hDistSt
                  unfold acceptWork Integrated.receiveWork
                  simp only [hRunSt, Bool.false_eq_true, ↓reduceIte]
                  have hEO : ∀ s0 : Integrated.LocalState Edge,
                      (Integrated.engageOrAck G root i e' s0).wakePending = s0.wakePending ∧
                      (Integrated.engageOrAck G root i e' s0).search = s0.search ∧
                      (Integrated.engageOrAck G root i e' s0).registrationPending = s0.registrationPending := by
                    intro s0; unfold Integrated.engageOrAck; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
                  cases job with
                  | register _ =>
                    simp only [workBufferLen, (hEO _).1, (hEO _).2.1, (hEO _).2.2, Integrated.perform]
                    exact le_rfl
                  | wake tag =>
                    simp only [workBufferLen, (hEO _).1, (hEO _).2.1, (hEO _).2.2, Integrated.perform]
                    by_cases hW : tag = (blockAt width st.epoch).base ∧ st.startParent = some e'
                    · simp only [hW.1, hW.2, and_self, ↓reduceIte]
                      have hOldSome : ∃ d, old i = some d := by
                        cases hO : old i with
                        | none =>
                          have hPN := parentsOnlyOld i hO
                          rw [hSPSt, hPN] at hW; cases hW.2
                        | some d => exact ⟨d, rfl⟩
                      obtain ⟨d, hO⟩ := hOldSome
                      have hStT := hOldSt d hO
                      simp only [Integrated.activate, hStT, ↓reduceIte]
                      exact le_rfl
                    · simp only [hW, ↓reduceIte]; exact le_rfl
                  | search fr =>
                    simp only [workBufferLen, (hEO _).1, (hEO _).2.1, (hEO _).2.2, Integrated.perform]
                    have hNoAcc : DelayedSeed.acceptSearch G i (blockAt width st.epoch) e' fr st.core.search = st.core.search := by
                      unfold DelayedSeed.acceptSearch HybridBFS.receive
                      rw [ite_eq_right]
                      intro hAcc
                      have hInTr : Integrated.Frame.work (.search fr) ∈ Integrated.transit (path.stateAt k) e' := by
                        rw [pathStates k (Nat.le_of_succ_le h2)]
                        change Integrated.Frame.work (.search fr) ∈
                          (transit (r.stateAt (first + k)) e').filterMap (fun p => blockFrame p.payload)
                        rw [hPop, List.filterMap_cons]
                        simp [blockFrame]
                      have hSnd := (integrated_distance_sound pathRun oldExact parentsOnlyOld k).2.2.2 e' fr hInTr
                      have hWalkI : HopWalk G root i (fr.distance + 1) := by
                        dsimp only [i]; rw [← hTgtE]; exact .extend (e := e') hSnd.1
                      classical
                      let dTrue := Nat.find (⟨fr.distance + 1, hWalkI⟩ : ∃ h, HopWalk G root i h)
                      have hTrueFr : i ∈ frontier G root dTrue :=
                        ⟨Nat.find_spec (⟨fr.distance + 1, hWalkI⟩ : ∃ h, HopWalk G root i h),
                         fun h' hlt => Nat.find_min (⟨fr.distance + 1, hWalkI⟩ : ∃ h, HopWalk G root i h) hlt⟩
                      have hTrueLe : dTrue ≤ fr.distance + 1 := Nat.find_min' _ hWalkI
                      have hLimSt : fr.distance + 1 ≤ (blockAt width epoch).limit := hEpSt ▸ hAcc.2.2.1
                      obtain ⟨d', hD', hd'Le⟩ := hDistSt dTrue (hTrueLe.trans hLimSt) hTrueFr
                      have hBet := hAcc.2.2.2
                      rw [hD'] at hBet; change fr.distance + 1 < d' at hBet; omega
                    simp only [hNoAcc, Registration.changeParent, ne_eq, not_true_eq_false, and_false, ↓reduceIte]
                    exact le_rfl
                by_cases hSame : ep = (node (r.stateAt (first + k)) (G.source e)).epoch
                · simp only [hSame, ↓reduceIte]
                  have hEpK : (node (r.stateAt (first + k)) i).epoch = epoch := hSame.symm.trans hEpP
                  have hSPK : (node (r.stateAt (first + k)) i).startParent = parents i := by
                    have hP' := hInK.parents_eq i; rw [phase_view_current hEpK] at hP'; exact hP'
                  have hRes := hNoInc (node (r.stateAt (first + k)) i) hEpK hSPK (hInK.running i)
                    (fun d hO => (hSetK.1 i d hO).2) (fun d hL hF => (hSetK.2 i d hL hF).2)
                  exact hRes
                · simp only [hSame, ↓reduceIte]
                  split_ifs with hAdm
                  · have hLt : (node (r.stateAt (first + k)) i).epoch < epoch := hEpP ▸ hAdm.1
                    have hSPK : (reset ep (node (r.stateAt (first + k)) i)).startParent = parents i := by
                      have hP' := hInK.parents_eq i; simp only [phaseView, hLt, ↓reduceIte] at hP'
                      rw [hEpP]; exact hP'
                    have hDr0 : workBufferLen (reset ep (node (r.stateAt (first + k)) i)) e = 0 := by
                      simp [workBufferLen, reset]
                    have hRes0 : workBufferLen (acceptWork G root width i e' job
                        (reset ep (node (r.stateAt (first + k)) i))) e ≤ 0 := by
                      rw [← hDr0]
                      exact hNoInc _ (by simp [reset, hEpP]) hSPK (by simp [reset, hInK.running i])
                        (fun d hO => absurd (hSetK.1 i d hO).1 (by omega))
                        (fun d hL hF => absurd (hSetK.2 i d hL hF).1 (by omega))
                    exact hRes0.trans (Nat.zero_le _)
                  · exact le_rfl
        exact hStepLe.trans hK
      · rw [other_endpoint hStep hAct]; exact hK

/-- Phase 3 settled state: all block distances settled, all local `.work` buffers empty,
and zero `.work` packets on any physical FIFO wire. -/
private def AllWorkDrained (G : Wiring Node Edge) (root : Node) (width epoch : Nat)
    (old : Node → Option Nat) (r : Path (Config Node Edge) (Act Node Edge)) (first m : Nat) : Prop :=
  AllBlockDistancesSettled G root width epoch old r first m ∧
  (∀ e : Edge, workBufferLen (node (r.stateAt (first + m)) (G.source e)) e = 0) ∧
  (∀ e : Edge, ∀ p ∈ transit (r.stateAt (first + m)) e, ∀ job, p.payload ≠ .work job)

omit [Fintype Node] [Fintype Edge] in
private lemma allWorkDrained_mono {first length m1 m2 : Nat}
    (run : r.IsExecution (network G root width)) (noStops : NoStops r)
    (start : InBlock G root epoch old parents (r.stateAt first))
    (window : PhaseWindow r root epoch first length)
    (init : (Integrated.network G root (blockAt width epoch) old parents).initial
      (blockConfig epoch (r.stateAt first)))
    (oldExact : ∀ i d, old i = some d ↔ d ≤ (blockAt width epoch).base ∧ i ∈ frontier G root d)
    (parentsOnlyOld : ∀ i, old i = none → parents i = none)
    (h12 : m1 ≤ m2) (h2 : m2 ≤ length)
    (h : AllWorkDrained G root width epoch old r first m1) :
    AllWorkDrained G root width epoch old r first m2 := by
  have hBufZero : ∀ m, m1 ≤ m → m ≤ length → ∀ e,
      workBufferLen (node (r.stateAt (first + m)) (G.source e)) e = 0 := by
    intro m hm1 hm2 e
    have hLe := workBufferLen_nonincreasing_after_settled run noStops start window init
      oldExact parentsOnlyOld h.1 le_rfl hm1 hm2 e
    have h0 := h.2.1 e; omega
  refine ⟨allBlockDistancesSettled_mono run noStops start window h12 h2 h.1, hBufZero m2 h12 h2, ?_⟩
  induction m2, h12 using Nat.le_induction with
  | base => exact h.2.2
  | succ k hk ih =>
    have hPrev := ih (Nat.le_of_succ_le h2)
    intro e p hp job
    cases hEv : r.events.get? (first + k) with
    | none =>
      have hSt : r.stateAt (first + (k + 1)) = r.stateAt (first + k) := by
        simp [Path.stateAt, hEv]
      rw [hSt] at hp; exact hPrev e p hp job
    | some ev =>
      rcases ev with ⟨a, u⟩
      have hPost : r.stateAt (first + (k + 1)) = u := by
        simp [Path.stateAt, hEv]
      have hStep := run.2 _ _ _ hEv
      rw [hPost] at hp
      have hPartW : Participates (PointToPoint.fifo e : Automaton (List Packet) (Act Node Edge))
          (transit (r.stateAt (first + k)) e) a (transit u e) := hStep.2 (.inr e)
      cases a with
      | invoke _ x => exact x.elim
      | internal _ _ | respond _ _ | stop _ =>
        have hEqW : transit u e = transit (r.stateAt (first + k)) e := by
          simpa [Participates, LabeledFIFO.channel, PointToPoint.port] using hPartW
        rw [hEqW] at hp; exact hPrev e p hp job
      | receive e' p' =>
        by_cases hEE : e' = e
        · subst e'
          have hPop : transit (r.stateAt (first + k)) e = p' :: transit u e := by
            simpa [Participates, LabeledFIFO.channel, PointToPoint.port, SerialFIFO.single, SerialFIFO.channel] using hPartW
          exact hPrev e p (by rw [hPop]; exact List.mem_cons_of_mem _ hp) job
        · have hEqW : transit u e = transit (r.stateAt (first + k)) e := by
            simpa [Participates, LabeledFIFO.channel, PointToPoint.port, hEE] using hPartW
          rw [hEqW] at hp; exact hPrev e p hp job
      | send e' p' =>
        by_cases hEE : e' = e
        · subst e'
          have hApp : transit u e = transit (r.stateAt (first + k)) e ++ [p'] := by
            simpa [Participates, LabeledFIFO.channel, PointToPoint.port, SerialFIFO.single, SerialFIFO.channel] using hPartW
          rw [hApp] at hp
          rcases List.mem_append.mp hp with hO | hN
          · exact hPrev e p hO job
          · simp only [List.mem_singleton] at hN; subst hN
            intro hW; have hLoc := actor_step hStep
            change localStep G root width (G.source e) (node (r.stateAt (first + k)) (G.source e))
              (.send e p) (node u (G.source e)) at hLoc
            cases p with | mk ep pay =>
            simp only at hW; subst hW
            rcases hLoc with ⟨_, _, _, next, hIn, _⟩
            have hBZ := hBufZero k hk (Nat.le_of_succ_le h2) e
            unfold workBufferLen at hBZ
            cases job with
            | wake _ => rcases hIn with ⟨_, _, _, hWP, _, _⟩; simp [hWP] at hBZ
            | search _ => rcases hIn with ⟨_, _, _, tl, hHd, _⟩; rw [hHd, List.length_cons] at hBZ; omega
            | register _ => rcases hIn with ⟨_, _, _, tl, hHd, _⟩; rw [hHd, List.length_cons] at hBZ; omega
        · have hEqW : transit u e = transit (r.stateAt (first + k)) e := by
            simpa [Participates, LabeledFIFO.channel, PointToPoint.port, hEE] using hPartW
          rw [hEqW] at hp; exact hPrev e p hp job

/-- Strong FIFO wire-flush bound: every packet already present in `transit (r.stateAt k) e`
is popped within `wireD` of `time k` (so any packet still in `transit (r.stateAt m) e` was
sent at some step `j ∈ [k, m)`). Unlike existential `WireDeliveryCap`, this cleanly handles
duplicate identical payloads (such as repeated `.ack` or `.register` packets) in a FIFO. -/
def WireFlushCap (r : Path (Config Node Edge) (Act Node Edge))
    (time : Nat → ℝ≥0) (wireD : ℝ≥0) : Prop :=
  ∀ e k, ∃ m ≥ k, time m ≤ time k + wireD ∧
    ∀ p ∈ transit (r.stateAt m) e, ∃ j, k ≤ j ∧ j < m ∧ ∃ u, r.events.get? j = some (.send e p, u)

omit [Fintype Node] [Fintype Edge] in
private lemma fifo_received_head' {s t : Config Node Edge} {e : Edge} {p : Packet}
    (step : (network G root width).step s (.receive e p) t) :
    transit s e = p :: transit t e := by
  have physical : Participates (PointToPoint.fifo e : Automaton (List Packet) (Act Node Edge))
      (transit s e) (.receive e p) (transit t e) := step.2 (.inr e)
  simpa [Participates, LabeledFIFO.channel, PointToPoint.port, SerialFIFO.single, SerialFIFO.channel] using physical

omit [Fintype Node] [Fintype Edge] in
private lemma fifo_appended' {s t : Config Node Edge} {e : Edge} {p : Packet}
    (step : (network G root width).step s (.send e p) t) :
    transit t e = transit s e ++ [p] := by
  have physical : Participates (PointToPoint.fifo e : Automaton (List Packet) (Act Node Edge))
      (transit s e) (.send e p) (transit t e) := step.2 (.inr e)
  simpa [Participates, LabeledFIFO.channel, PointToPoint.port, SerialFIFO.single, SerialFIFO.channel] using physical

omit [Fintype Node] [Fintype Edge] in
private lemma fifo_other_action' {s t : Config Node Edge} {e : Edge} {a : Act Node Edge}
    (step : (network G root width).step s a t)
    (hOther : ∀ p, a ≠ .send e p ∧ a ≠ .receive e p) :
    transit t e = transit s e := by
  have physical : Participates (PointToPoint.fifo e : Automaton (List Packet) (Act Node Edge))
      (transit s e) a (transit t e) := step.2 (.inr e)
  cases a with
  | send e' p =>
    have hNe : e' ≠ e := fun h => (hOther p).1 (by rw [h])
    simpa [Participates, LabeledFIFO.channel, PointToPoint.port, hNe] using physical
  | receive e' p =>
    have hNe : e' ≠ e := fun h => (hOther p).2 (by rw [h])
    simpa [Participates, LabeledFIFO.channel, PointToPoint.port, hNe] using physical
  | internal _ _ | respond _ _ | stop _ =>
    simpa [Participates, LabeledFIFO.channel, PointToPoint.port] using physical
  | invoke _ x => exact x.elim

/-- Concrete FIFO head-delivery cap `d_wire` + global transit occupancy bound `Q` yields
`WireFlushCap r time (Q * d_wire)` directly from `Admissible`. -/
theorem wire_flush_cap_of_fifo_cap
    (run : r.IsExecution (network G root width))
    (clock : r.Admissible (tasks G root width) bound time)
    {Q : Nat} {d_wire : ℝ≥0}
    (hTransitLe : ∀ e n, (transit (r.stateAt n) e).length ≤ Q)
    (fifoCap : ∀ e : Edge, ∃ b, bound ⟨.inr e, ()⟩ = some b ∧ b.val ≤ d_wire) :
    WireFlushCap r time ((Q : ℝ≥0) * d_wire) := by
  intro e k0
  obtain ⟨bDur, hbEq, hbLe⟩ := fifoCap e
  have hFifoEnabled : ∀ k hd tl, transit (r.stateAt k) e = hd :: tl →
      (tasks G root width).Enabled ⟨.inr e, ()⟩ (r.stateAt k) := by
    intro k hd tl hEq
    let family := PointToPoint.localTasks (endpoints G root width) (processTasks G root width)
    have hNonempty : transit (r.stateAt k) e ≠ [] := by rw [hEq]; exact List.cons_ne_nil hd tl
    have hLoc := (LabeledFIFO.deliveryTask_enabled_iff (Act := Act Node Edge)
      (PointToPoint.port e) (PointToPoint.Action.receive e)
      (fun packet => by simp [PointToPoint.port]) (transit (r.stateAt k) e)).mpr hNonempty
    exact (family_task_enabled_iff (PointToPoint.compatible (endpoints G root width)) family
      (r.stateAt k) (.inr e) ()).mpr hLoc
  have hHeadPop : ∀ k hd tl, transit (r.stateAt k) e = hd :: tl →
      ∃ j ≥ k, ∃ suf, transit (r.stateAt (j + 1)) e = tl ++ suf ∧
        (∀ p ∈ suf, ∃ sIdx, k ≤ sIdx ∧ sIdx ≤ j ∧ ∃ u, r.events.get? sIdx = some (.send e p, u)) ∧
        time (j + 1) ≤ time k + d_wire := by
    intro k hd tl hEq
    obtain ⟨j, hkj, ⟨actJ, tJ, hEvJ, hMemJ | hDisJ⟩, hTimeJ, hNoClose⟩ :=
      clock.firstClose hbEq (hFifoEnabled k hd tl hEq)
    all_goals
      have hBefore : ∀ m, k ≤ m → m ≤ j → ∃ suf, transit (r.stateAt m) e = hd :: (tl ++ suf) ∧
          ∀ p ∈ suf, ∃ sIdx, k ≤ sIdx ∧ sIdx < m ∧ ∃ u, r.events.get? sIdx = some (.send e p, u) := by
        intro m hkm hmj
        induction m, hkm using Nat.le_induction with
        | base => exact ⟨[], by simpa using hEq, fun _ h => by cases h⟩
        | succ m' hm' ihM =>
          obtain ⟨suf, hEq', hOrig'⟩ := ihM (by omega)
          cases hEvM : r.events.get? m' with
          | none =>
            refine ⟨suf, by simpa [Path.stateAt, hEvM] using hEq', fun p hp => ?_⟩
            obtain ⟨sIdx, h1, h2, u, hE⟩ := hOrig' p hp
            exact ⟨sIdx, h1, by omega, u, hE⟩
          | some evM =>
            rcases evM with ⟨actM, uM⟩
            have hPM : r.stateAt (m' + 1) = uM := by simp [Path.stateAt, hEvM]
            have hStepM := run.2 m' actM uM hEvM
            cases actM with
            | send e' p' =>
              by_cases hEqE : e' = e
              · subst e'
                have hA := fifo_appended' hStepM
                refine ⟨suf ++ [p'], by rw [hPM, hA, hEq']; simp [List.append_assoc], fun p hp => ?_⟩
                rcases List.mem_append.mp hp with hO | hN
                · obtain ⟨sIdx, h1, h2, u, hE⟩ := hOrig' p hO; exact ⟨sIdx, h1, by omega, u, hE⟩
                · simp only [List.mem_singleton] at hN; subst hN
                  exact ⟨m', hm', Nat.lt_succ_self m', uM, hEvM⟩
              · have hO := fifo_other_action' hStepM (fun _ => ⟨fun h => hEqE (by injection h), by simp⟩)
                refine ⟨suf, by rw [hPM, hO]; exact hEq', fun p hp => ?_⟩
                obtain ⟨sIdx, h1, h2, u, hE⟩ := hOrig' p hp; exact ⟨sIdx, h1, by omega, u, hE⟩
            | receive e' p' =>
              by_cases hEqE : e' = e
              · subst e'
                exfalso; exact hNoClose m' hm' (by omega)
                  ⟨.receive e p', uM, hEvM, Or.inl (by simp [tasks, PointToPoint.tasks, familyTaskPartition, PointToPoint.localTasks, LabeledFIFO.deliveryTask, PointToPoint.port])⟩
              · have hO := fifo_other_action' hStepM (fun _ => ⟨by simp, fun h => hEqE (by injection h)⟩)
                refine ⟨suf, by rw [hPM, hO]; exact hEq', fun p hp => ?_⟩
                obtain ⟨sIdx, h1, h2, u, hE⟩ := hOrig' p hp; exact ⟨sIdx, h1, by omega, u, hE⟩
            | internal _ _ | respond _ _ | stop _ =>
              have hO := fifo_other_action' (e := e) hStepM (fun _ => ⟨by simp, by simp⟩)
              refine ⟨suf, by rw [hPM, hO]; exact hEq', fun p hp => ?_⟩
              obtain ⟨sIdx, h1, h2, u, hE⟩ := hOrig' p hp; exact ⟨sIdx, h1, by omega, u, hE⟩
            | invoke _ x => exact x.elim
      obtain ⟨sufJ, hEqJ, hOrigJ⟩ := hBefore j hkj le_rfl
    · cases actJ with
      | receive e' p' =>
        have hEqE : e' = e := by
          simpa [tasks, PointToPoint.tasks, familyTaskPartition, PointToPoint.localTasks, LabeledFIFO.deliveryTask, PointToPoint.port] using hMemJ
        subst e'
        have hHd := fifo_received_head' (run.2 j (.receive e p') tJ hEvJ)
        rw [hEqJ] at hHd
        obtain ⟨_, hTlEq⟩ := List.cons.inj hHd
        have hPJ : r.stateAt (j + 1) = tJ := by simp [Path.stateAt, hEvJ]
        refine ⟨j, hkj, sufJ, hPJ ▸ hTlEq.symm, fun p hp => ?_, hTimeJ.trans (add_le_add le_rfl hbLe)⟩
        obtain ⟨sIdx, h1, h2, u, hE⟩ := hOrigJ p hp; exact ⟨sIdx, h1, by omega, u, hE⟩
      | _ => simp [tasks, PointToPoint.tasks, familyTaskPartition, PointToPoint.localTasks, LabeledFIFO.deliveryTask, PointToPoint.port] at hMemJ
    · rw [← Path.poststate hEvJ] at hDisJ
      have hPJ : r.stateAt (j + 1) = tJ := by simp [Path.stateAt, hEvJ]
      have hStepJ := run.2 j actJ tJ hEvJ
      cases actJ with
      | send e' p' =>
        by_cases hEqE : e' = e
        · subst e'
          have hA := fifo_appended' hStepJ
          exfalso; exact hDisJ (hFifoEnabled (j + 1) hd (tl ++ sufJ ++ [p']) (by rw [hPJ, hA, hEqJ]; simp [List.append_assoc]))
        · have hO := fifo_other_action' hStepJ (fun _ => ⟨fun h => hEqE (by injection h), by simp⟩)
          exfalso; exact hDisJ (hFifoEnabled (j + 1) hd (tl ++ sufJ) (by rw [hPJ, hO]; exact hEqJ))
      | receive e' p' =>
        by_cases hEqE : e' = e
        · subst e'
          have hHd := fifo_received_head' hStepJ
          rw [hEqJ] at hHd
          obtain ⟨_, hTlEq⟩ := List.cons.inj hHd
          refine ⟨j, hkj, sufJ, hPJ ▸ hTlEq.symm, fun p hp => ?_, hTimeJ.trans (add_le_add le_rfl hbLe)⟩
          obtain ⟨sIdx, h1, h2, u, hE⟩ := hOrigJ p hp; exact ⟨sIdx, h1, by omega, u, hE⟩
        · have hO := fifo_other_action' hStepJ (fun _ => ⟨by simp, fun h => hEqE (by injection h)⟩)
          exfalso; exact hDisJ (hFifoEnabled (j + 1) hd (tl ++ sufJ) (by rw [hPJ, hO]; exact hEqJ))
      | internal _ _ | respond _ _ | stop _ =>
        have hO := fifo_other_action' (e := e) hStepJ (fun _ => ⟨by simp, by simp⟩)
        exfalso; exact hDisJ (hFifoEnabled (j + 1) hd (tl ++ sufJ) (by rw [hPJ, hO]; exact hEqJ))
      | invoke _ x => exact x.elim
  have hFlush : ∀ (len : Nat) (k : Nat) (pre suf : List Packet),
      pre.length ≤ len →
      transit (r.stateAt k) e = pre ++ suf →
      (∀ p ∈ suf, ∃ sIdx, k0 ≤ sIdx ∧ sIdx < k ∧ ∃ u, r.events.get? sIdx = some (.send e p, u)) →
      k0 ≤ k →
      ∃ m ≥ k, time m ≤ time k + (len : ℝ≥0) * d_wire ∧
        ∀ p ∈ transit (r.stateAt m) e, ∃ j, k0 ≤ j ∧ j < m ∧ ∃ u, r.events.get? j = some (.send e p, u) := by
    intro len
    induction len with
    | zero =>
      intro k pre suf hLen hEq hSuf _
      have hNil : pre = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hLen)
      subst hNil; simp only [List.nil_append] at hEq
      exact ⟨k, le_rfl, by simp, fun p hp => hSuf p (hEq ▸ hp)⟩
    | succ len' ih =>
      intro k pre suf hLen hEq hSuf hk0k
      cases pre with
      | nil =>
        simp only [List.nil_append] at hEq
        exact ⟨k, le_rfl, le_add_of_nonneg_right (by positivity), fun p hp => hSuf p (hEq ▸ hp)⟩
      | cons hd pre' =>
        simp only [List.cons_append] at hEq
        obtain ⟨j1, hkj1, suf1, hNext1, hOrig1, hTime1⟩ := hHeadPop k hd (pre' ++ suf) hEq
        have hNextEq : transit (r.stateAt (j1 + 1)) e = pre' ++ (suf ++ suf1) := by
          rw [hNext1, List.append_assoc]
        have hSufNew : ∀ p ∈ suf ++ suf1, ∃ sIdx, k0 ≤ sIdx ∧ sIdx < j1 + 1 ∧ ∃ u, r.events.get? sIdx = some (.send e p, u) := by
          intro p hp
          rcases List.mem_append.mp hp with h1 | h2
          · obtain ⟨sIdx, a1, a2, u, hE⟩ := hSuf p h1; exact ⟨sIdx, a1, by omega, u, hE⟩
          · obtain ⟨sIdx, a1, a2, u, hE⟩ := hOrig1 p h2; exact ⟨sIdx, by omega, by omega, u, hE⟩
        obtain ⟨m, hj1m, hTimeM, hOrigM⟩ := ih (j1 + 1) pre' (suf ++ suf1) (by simp at hLen; omega) hNextEq hSufNew (by omega)
        refine ⟨m, by omega, ?_, hOrigM⟩
        calc time m ≤ time (j1 + 1) + (len' : ℝ≥0) * d_wire := hTimeM
          _ ≤ (time k + d_wire) + (len' : ℝ≥0) * d_wire := add_le_add hTime1 le_rfl
          _ = time k + ((len' + 1 : Nat) : ℝ≥0) * d_wire := by push_cast; ring
  obtain ⟨m, hm, hTm, hOrig⟩ := hFlush Q k0 (transit (r.stateAt k0) e) [] (hTransitLe e k0)
    (by simp) (fun _ h => by cases h) le_rfl
  exact ⟨m, hm, hTm, hOrig⟩

/-- Utility: if no packet matching `pred : Packet → Bool` is sent on `e` during `[first + m0, first + length)`,
then under `WireFlushCap r time wireD`, within `+ wireD` after `m0` (or by `first + length`),
no packet matching `pred` remains in `transit _ e`! -/
private lemma wire_filter_drained_by {first length m0 : Nat} {wireD : ℝ≥0}
    (clock : r.Admissible (tasks G root width) bound time)
    (flush : WireFlushCap r time wireD)
    (_hm0 : m0 ≤ length) (e : Edge) (pred : Packet → Bool)
    (hNoNew : ∀ k, first + m0 ≤ k → k < first + length → ∀ p u,
      r.events.get? k = some (.send e p, u) → pred p = false) :
    ByCutoff time first length (time (first + m0) + wireD)
      (fun m => m0 ≤ m ∧ ∀ p ∈ transit (r.stateAt (first + m)) e, pred p = false) := by
  obtain ⟨mAbs, hmAbsGe, hTimeAbs, hOrig⟩ := flush e (first + m0)
  by_cases hOut : first + length ≤ mAbs
  · exact Or.inl ((clock.mono hOut).trans hTimeAbs)
  · push Not at hOut
    let m := mAbs - first
    have hmEq : first + m = mAbs := by omega
    refine Or.inr ⟨m, by omega, hmEq.symm ▸ hTimeAbs, by omega, fun p hp => ?_⟩
    obtain ⟨j, h1, h2, u, hEvJ⟩ := hOrig p (hmEq ▸ hp)
    exact hNoNew j h1 (by omega) p u hEvJ

/-- Phase 3: Global `.work` buffer & wire drain deadline:
`T_work_empty = T_search + (2 * width + 1) * ell + wireD`. -/
private lemma epoch_all_work_drained_by {first length H_old : Nat} {ell wireD : ℝ≥0}
    (run : r.IsExecution (network G root width)) (noStops : NoStops r)
    (clock : r.Admissible (tasks G root width) bound time)
    (start : InBlock G root epoch old parents (r.stateAt first))
    (window : PhaseWindow r root epoch first length)
    (init : (Integrated.network G root (blockAt width epoch) old parents).initial
      (blockConfig epoch (r.stateAt first)))
    (oldExact : ∀ i d, old i = some d ↔ d ≤ (blockAt width epoch).base ∧ i ∈ frontier G root d)
    (oldParents : Integrated.OldParentsCorrect G old parents)
    (parentsOnlyOld : ∀ i, old i = none → parents i = none)
    (oldBounded : ∀ i d, old i = some d → d ≤ H_old)
    (posWidth : 0 < width)
    (wire : WireDeliveryCap r time wireD)
    (flush : WireFlushCap r time wireD)
    (workCap : ∀ e : Edge, ∃ b, bound ⟨.inl (G.source e), .inl ⟨e, rfl⟩⟩ = some b ∧ b.val ≤ ell)
    (beginCap : ∃ b, bound ⟨.inl root, .inr (.inr (.inr (.inl (.block .begin))))⟩ = some b ∧ b.val ≤ ell) :
    let T_search := (time first + ell + (H_old : ℝ≥0) * (ell + wireD)) +
      (width : ℝ≥0) * (((2 * width + 1 : Nat) : ℝ≥0) * ell + wireD)
    let T_work_empty := T_search + (((2 * width + 1 : Nat) : ℝ≥0) * ell + wireD)
    ByCutoff time first length T_work_empty (AllWorkDrained G root width epoch old r first) := by
  intro T_search T_work_empty
  have oldWithin : ∀ i d, old i = some d → d ≤ (blockAt width epoch).base :=
    fun i d h => ((oldExact i d).mp h).1
  have hSettled := epoch_all_block_distances_settled_by run noStops clock start window init
    oldExact oldParents oldBounded posWidth wire workCap beginCap
  rcases hSettled with hEnd | ⟨m0, hm0Le, hTime0, hSet0⟩
  · exact Or.inl (hEnd.trans (le_add_of_nonneg_right (by positivity)))
  · -- Step 3a: drain all local `.work` buffers across all `e : Edge` within `+ (2 * width + 1) * ell`:
    let T_buf := T_search + ((2 * width + 1 : Nat) : ℝ≥0) * ell
    have hBaseBuf : time first ≤ T_buf := by
      have h0 : time first ≤ time (first + m0) := clock.mono (Nat.le_add_right _ _)
      exact (h0.trans hTime0).trans (le_add_of_nonneg_right (by positivity))
    have hEachBuf : ∀ e : Edge, ByCutoff time first length T_buf
        (fun m => m0 ≤ m ∧ workBufferLen (node (r.stateAt (first + m)) (G.source e)) e = 0) := by
      intro e
      have hBnd := (epoch_port_traffic_bounds run noStops start window init oldWithin posWidth e).1
      obtain ⟨m1, hm01, hm1Le, hTime1, hRes1⟩ :=
        epoch_work_port_empty_by run noStops clock start window init hm0Le e hBnd (workCap e)
      have hTime1Bnd : time (first + m1) ≤ T_buf := by
        have hSub : ((2 * width + 1 - epochWorkSendsOn r first e m0 : Nat) : ℝ≥0) ≤
            ((2 * width + 1 : Nat) : ℝ≥0) := by exact_mod_cast Nat.sub_le (2 * width + 1) _
        calc time (first + m1)
            ≤ time (first + m0) + ((2 * width + 1 - epochWorkSendsOn r first e m0 : Nat) : ℝ≥0) * ell := hTime1
          _ ≤ time (first + m0) + ((2 * width + 1 : Nat) : ℝ≥0) * ell :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_right hSub zero_le)
          _ ≤ T_buf := add_le_add hTime0 le_rfl
      rcases hRes1 with rfl | hBuf0
      · exact Or.inl hTime1Bnd
      · exact Or.inr ⟨m1, hm1Le, hTime1Bnd, hm01, hBuf0⟩
    have hAllBuf := byCutoff_forall_monotone hBaseBuf
      (fun e m => m0 ≤ m ∧ workBufferLen (node (r.stateAt (first + m)) (G.source e)) e = 0)
      (fun e m1 m2 h12 h2 h => ⟨h.1.trans h12, by
        have hLe := workBufferLen_nonincreasing_after_settled run noStops start window init
          oldExact parentsOnlyOld hSet0 h.1 h12 h2 e
        omega⟩)
      hEachBuf
    rcases hAllBuf with hEnd | ⟨mBuf, hmBufLe, hTimeBuf, hBufAll⟩
    · exact Or.inl (hEnd.trans (by
        have hEq : T_work_empty = T_buf + wireD := by dsimp only [T_buf, T_work_empty]; ring
        rw [hEq]; exact le_add_of_nonneg_right zero_le))
    · let mB := max m0 mBuf
      have hm0B : m0 ≤ mB := le_max_left _ _
      have hmBufB : mBuf ≤ mB := le_max_right _ _
      have hmBLe : mB ≤ length := max_le hm0Le hmBufLe
      have hTimeB : time (first + mB) ≤ T_buf := by
        rcases le_total m0 mBuf with h | h
        · rw [show mB = mBuf from max_eq_right h]; exact hTimeBuf
        · rw [show mB = m0 from max_eq_left h]; exact hTime0.trans (le_add_of_nonneg_right (by positivity))
      have hSetB := allBlockDistancesSettled_mono run noStops start window hm0B hmBLe hSet0
      have hBufB : ∀ e : Edge, workBufferLen (node (r.stateAt (first + mB)) (G.source e)) e = 0 := by
        intro e
        have hLe := workBufferLen_nonincreasing_after_settled run noStops start window init
          oldExact parentsOnlyOld hSet0 (hBufAll e).1 hmBufB hmBLe e
        have h0 := (hBufAll e).2; omega
      have hBufAfter : ∀ m, mB ≤ m → m ≤ length → ∀ e,
          workBufferLen (node (r.stateAt (first + m)) (G.source e)) e = 0 := by
        intro m hm1 hm2 e
        have hLe := workBufferLen_nonincreasing_after_settled run noStops start window init
          oldExact parentsOnlyOld hSetB le_rfl hm1 hm2 e
        have h0 := hBufB e; omega
      let isWorkPkt : Packet → Bool := fun p => match p.payload with | .work _ => true | _ => false
      have hNoNewWork : ∀ e k, first + mB ≤ k → k < first + length → ∀ p u,
          r.events.get? k = some (.send e p, u) → isWorkPkt p = false := by
        intro e k h1 h2 p u hEvK
        rcases p with ⟨ep, pay⟩
        cases pay with
        | ack _ | finish => simp [isWorkPkt]
        | work job =>
          exfalso
          have hLoc := actor_step (run.2 k (.send e ⟨ep, .work job⟩) u hEvK)
          change localStep G root width (G.source e) (node (r.stateAt k) (G.source e))
            (.send e ⟨ep, .work job⟩) (node u (G.source e)) at hLoc
          rcases hLoc with ⟨_, _, _, next, hIn, _⟩
          have hBZ := hBufAfter (k - first) (by omega) (by omega) e
          rw [show first + (k - first) = k by omega] at hBZ
          unfold workBufferLen at hBZ
          cases job with
          | wake _ => rcases hIn with ⟨_, _, _, hWP, _, _⟩; simp [hWP] at hBZ
          | search _ => rcases hIn with ⟨_, _, _, tl, hHd, _⟩; rw [hHd, List.length_cons] at hBZ; omega
          | register _ => rcases hIn with ⟨_, _, _, tl, hHd, _⟩; rw [hHd, List.length_cons] at hBZ; omega
      have hBaseW : time first ≤ T_work_empty :=
        hBaseBuf.trans (by
          have hEq : T_work_empty = T_buf + wireD := by dsimp only [T_buf, T_work_empty]; ring
          rw [hEq]; exact le_add_of_nonneg_right zero_le)
      have hEachWire : ∀ e : Edge, ByCutoff time first length T_work_empty
          (fun m => mB ≤ m ∧ ∀ p ∈ transit (r.stateAt (first + m)) e, isWorkPkt p = false) := by
        intro e
        have hD := wire_filter_drained_by clock flush hmBLe e isWorkPkt (hNoNewWork e)
        exact byCutoff_mono_time (by
          calc time (first + mB) + wireD ≤ T_buf + wireD := add_le_add hTimeB le_rfl
            _ = T_work_empty := by dsimp only [T_buf, T_work_empty]; ring) hD
      have hWireMono : ∀ e m1 m2, m1 ≤ m2 → m2 ≤ length →
          (mB ≤ m1 ∧ ∀ p ∈ transit (r.stateAt (first + m1)) e, isWorkPkt p = false) →
          (mB ≤ m2 ∧ ∀ p ∈ transit (r.stateAt (first + m2)) e, isWorkPkt p = false) := by
        intro e m1 m2 h12 h2 h1
        refine ⟨h1.1.trans h12, ?_⟩
        induction m2, h12 using Nat.le_induction with
        | base => exact h1.2
        | succ k hk ih =>
          have hPrev := ih (Nat.le_of_succ_le h2)
          intro p hp
          cases hEv : r.events.get? (first + k) with
          | none =>
            have hSt : r.stateAt (first + (k + 1)) = r.stateAt (first + k) := by
              simp [Path.stateAt, hEv]
            rw [hSt] at hp; exact hPrev p hp
          | some ev =>
            rcases ev with ⟨a, u⟩
            have hPost : r.stateAt (first + (k + 1)) = u := by
              simp [Path.stateAt, hEv]
            have hStep := run.2 _ _ _ hEv
            rw [hPost] at hp
            cases a with
            | invoke _ x => exact x.elim
            | internal _ _ | respond _ _ | stop _ =>
              rw [fifo_other_action' (e := e) hStep (fun _ => ⟨by simp, by simp⟩)] at hp; exact hPrev p hp
            | receive e' p' =>
              by_cases hEE : e' = e
              · subst e'; exact hPrev p (by rw [fifo_received_head' hStep]; exact List.mem_cons_of_mem _ hp)
              · rw [fifo_other_action' hStep (fun _ => ⟨by simp, fun h => hEE (by injection h)⟩)] at hp; exact hPrev p hp
            | send e' p' =>
              by_cases hEE : e' = e
              · subst e'
                rw [fifo_appended' hStep] at hp
                rcases List.mem_append.mp hp with hO | hN
                · exact hPrev p hO
                · simp only [List.mem_singleton] at hN; subst hN
                  exact hNoNewWork e (first + k) (by omega) (by omega) p u hEv
              · rw [fifo_other_action' hStep (fun _ => ⟨fun h => hEE (by injection h), by simp⟩)] at hp; exact hPrev p hp
      have hAllW := byCutoff_forall_monotone hBaseW _ hWireMono hEachWire
      rcases hAllW with hEnd | ⟨mW, hmWLe, hTimeW, hWAll⟩
      · exact Or.inl hEnd
      · let mFinal := max mB mW
        have hmBF : mB ≤ mFinal := le_max_left _ _
        have hmWF : mW ≤ mFinal := le_max_right _ _
        have hmFLe : mFinal ≤ length := max_le hmBLe hmWLe
        have hTimeF : time (first + mFinal) ≤ T_work_empty := by
          rcases le_total mB mW with h | h
          · rw [show mFinal = mW from max_eq_right h]; exact hTimeW
          · rw [show mFinal = mB from max_eq_left h]
            exact hTimeB.trans (by
              have hEq : T_work_empty = T_buf + wireD := by dsimp only [T_buf, T_work_empty]; ring
              rw [hEq]; exact le_add_of_nonneg_right zero_le)
        refine Or.inr ⟨mFinal, hmFLe, hTimeF,
          allBlockDistancesSettled_mono run noStops start window hmBF hmFLe hSetB,
          hBufAfter mFinal hmBF hmFLe, fun e p hp job hEq => ?_⟩
        have hWF := (hWireMono e mW mFinal hmWF hmFLe (hWAll e)).2 p hp
        simp [isWorkPkt, hEq] at hWF

omit [Fintype Node] [Fintype Edge] in
/-- Phase 4 helper: after `AllWorkDrained m0`, `engagedVia` can only transition `some e → none`
(never `none → some _` or `some e1 → some e2`), and `acks e` can never increase on any port `e`
where `(node ... (G.source e)).core.engagedVia ≠ some (G.reverse e)`. -/
private lemma after_work_drained_step {first length m0 k : Nat}
    (run : r.IsExecution (network G root width)) (noStops : NoStops r)
    (start : InBlock G root epoch old parents (r.stateAt first))
    (window : PhaseWindow r root epoch first length)
    (init : (Integrated.network G root (blockAt width epoch) old parents).initial
      (blockConfig epoch (r.stateAt first)))
    (oldExact : ∀ i d, old i = some d ↔ d ≤ (blockAt width epoch).base ∧ i ∈ frontier G root d)
    (parentsOnlyOld : ∀ i, old i = none → parents i = none)
    (hDr : AllWorkDrained G root width epoch old r first m0)
    (hk1 : m0 ≤ k) (hk2 : k < length) :
    (∀ i e, (node (r.stateAt (first + (k + 1))) i).core.engagedVia = some e →
      (node (r.stateAt (first + k)) i).core.engagedVia = some e) ∧
    (∀ e, (node (r.stateAt (first + k)) (G.source e)).core.engagedVia ≠ some (G.reverse e) →
      (node (r.stateAt (first + (k + 1))) (G.source e)).core.acks e ≤
        (node (r.stateAt (first + k)) (G.source e)).core.acks e) := by
  have hDrK := allWorkDrained_mono run noStops start window init oldExact parentsOnlyOld hk1 (Nat.le_of_lt hk2) hDr
  cases hEv : r.events.get? (first + k) with
  | none =>
    have hSt : r.stateAt (first + (k + 1)) = r.stateAt (first + k) := by
      simp [Path.stateAt, hEv]
    rw [hSt]; exact ⟨fun _ _ h => h, fun _ _ => le_rfl⟩
  | some ev =>
    rcases ev with ⟨a, u⟩
    have hPost : r.stateAt (first + (k + 1)) = u := by
      simp [Path.stateAt, hEv]
    have hStep := run.2 _ _ _ hEv
    rw [hPost]
    -- Helper: `.receive e' p` cannot be a `.work` packet because `hDrK.2.2` says zero `.work` on wire!
    have hNoWorkRecv : ∀ e' p, a = .receive e' p → ∀ job, p.payload ≠ .work job := by
      intro e' p hEq job
      subst hEq
      have hPop := fifo_received_head' hStep
      exact hDrK.2.2 e' p (by rw [hPop]; exact List.mem_cons_self ..) job
    refine ⟨?_, ?_⟩
    · intro i e hEng
      by_cases hAct : actor G a = i
      · have hLoc := hAct ▸ actor_step hStep
        cases a with
        | invoke _ x => exact x.elim
        | stop _ => rcases hLoc with ⟨_, hEq⟩; rw [hEq] at hEng; exact hEng
        | respond _ _ => rcases hLoc with ⟨_, _, _, _, _, hEq⟩; rw [hEq] at hEng; exact hEng
        | internal _ c =>
          cases c with
          | advance =>
            rcases hLoc with ⟨_, hIsRoot, _, _, _, _, _, hEq⟩
            have hEpB := (actual_phase_interval run noStops start window (k + 1) hk2).epochBound i
            have hInK := actual_phase_interval run noStops start window k (Nat.le_of_lt hk2)
            rw [hPost, hEq, hIsRoot, hInK.rootEpoch] at hEpB; simp [reset] at hEpB
          | finish => rcases hLoc with ⟨_, _, _, _, _, _, _, hEq⟩; rw [hEq] at hEng; exact hEng
          | close =>
            rcases hLoc with ⟨_, _, next, hIn, hEq⟩
            rcases hIn with ⟨_, _, _, _, _, _, hN⟩; rw [hEq, hN] at hEng; exact hEng
          | block cmd =>
            rcases hLoc with ⟨_, _, next, hIn, hEq⟩
            cases cmd with
            | begin =>
              rcases hIn with ⟨_, _, _, _, hN⟩; rw [hEq, hN] at hEng
              unfold Integrated.activate at hEng; split_ifs at hEng <;> exact hEng
            | release =>
              rcases hIn with ⟨_, _, _, _, _, _, hN⟩; rw [hEq, hN] at hEng; cases hEng
        | send _ p =>
          rcases p with ⟨ep, pay⟩
          cases pay with
          | finish => rcases hLoc with ⟨_, _, _, _, _, hEq⟩; rw [hEq] at hEng; exact hEng
          | ack _ =>
            rcases hLoc with ⟨_, _, _, _, next, hIn, hEq⟩
            rcases hIn with ⟨_, _, _, hN⟩; rw [hEq, hN] at hEng; exact hEng
          | work job =>
            rcases hLoc with ⟨_, _, _, next, hIn, hEq⟩
            cases job with
            | wake _ => rcases hIn with ⟨_, _, _, _, _, hN⟩; rw [hEq, hN] at hEng; exact hEng
            | search _ => rcases hIn with ⟨_, _, _, _, _, hN⟩; rw [hEq, hN] at hEng; exact hEng
            | register _ => rcases hIn with ⟨_, _, _, _, _, hN⟩; rw [hEq, hN] at hEng; exact hEng
        | receive e' p =>
          rcases hLoc with ⟨_, hEq⟩; rw [hEq] at hEng; unfold receivePacket at hEng
          by_cases hDis : ((node (r.stateAt (first + k)) i).core.stopped ||
              (node (r.stateAt (first + k)) i).finished) = true
          · simp only [hDis, ↓reduceIte] at hEng; exact hEng
          · have hDisF : ((node (r.stateAt (first + k)) i).core.stopped ||
                (node (r.stateAt (first + k)) i).finished) = false := Bool.eq_false_iff.mpr hDis
            simp only [hDisF, Bool.false_eq_true, ↓reduceIte] at hEng
            rcases p with ⟨ep, pay⟩
            cases pay with
            | work job => exact (hNoWorkRecv e' ⟨ep, .work job⟩ rfl job rfl).elim
            | finish => split_ifs at hEng <;> exact hEng
            | ack _ => split_ifs at hEng <;> exact hEng
      · rw [other_endpoint hStep hAct] at hEng; exact hEng
    · intro e hNotEng
      by_cases hAct : actor G a = G.source e
      · have hLoc := hAct ▸ actor_step hStep
        cases a with
        | invoke _ x => exact x.elim
        | stop _ => rcases hLoc with ⟨_, hEq⟩; rw [hEq]
        | respond _ _ => rcases hLoc with ⟨_, _, _, _, _, hEq⟩; rw [hEq]
        | internal _ c =>
          cases c with
          | advance =>
            rcases hLoc with ⟨_, hIsRoot, _, _, _, _, _, hEq⟩
            have hEpB := (actual_phase_interval run noStops start window (k + 1) hk2).epochBound (G.source e)
            have hInK := actual_phase_interval run noStops start window k (Nat.le_of_lt hk2)
            rw [hPost, hEq, hIsRoot, hInK.rootEpoch] at hEpB; simp [reset] at hEpB
          | finish => rcases hLoc with ⟨_, _, _, _, _, _, _, hEq⟩; rw [hEq]; exact le_rfl
          | close =>
            rcases hLoc with ⟨_, _, next, hIn, hEq⟩
            rcases hIn with ⟨_, _, _, _, _, _, hN⟩; rw [hEq, hN]
          | block cmd =>
            rcases hLoc with ⟨_, _, next, hIn, hEq⟩
            cases cmd with
            | begin =>
              rcases hIn with ⟨_, _, _, _, hN⟩; rw [hEq, hN]
              unfold Integrated.activate; split_ifs <;> exact le_rfl
            | release =>
              rcases hIn with ⟨_, _, _, _, eEng, hEngEq, hN⟩; rw [hEq, hN]
              have hNeRev : e ≠ G.reverse eEng := by
                intro hEq; subst hEq; rw [G.reverse_reverse] at hNotEng; exact hNotEng hEngEq
              simp [Function.update_of_ne hNeRev]
        | send e' p =>
          rcases p with ⟨ep, pay⟩
          cases pay with
          | finish => rcases hLoc with ⟨_, _, _, _, _, hEq⟩; rw [hEq]
          | work job =>
            rcases hLoc with ⟨_, _, _, next, hIn, hEq⟩
            cases job with
            | wake _ => rcases hIn with ⟨_, _, _, _, _, hN⟩; rw [hEq, hN]
            | search _ => rcases hIn with ⟨_, _, _, _, _, hN⟩; rw [hEq, hN]
            | register _ => rcases hIn with ⟨_, _, _, _, _, hN⟩; rw [hEq, hN]
          | ack _ =>
            rcases hLoc with ⟨_, _, _, _, next, hIn, hEq⟩
            rcases hIn with ⟨_, _, _, hN⟩; rw [hEq, hN]
            by_cases hEE : e' = e
            · subst hEE; simp only [Function.update_self]; omega
            · simp [Function.update_of_ne (Ne.symm hEE)]
        | receive e' p =>
          rcases hLoc with ⟨_, hEq⟩; rw [hEq]; unfold receivePacket
          by_cases hDis : ((node (r.stateAt (first + k)) (G.source e)).core.stopped ||
              (node (r.stateAt (first + k)) (G.source e)).finished) = true
          · simp only [hDis, ↓reduceIte]; exact le_rfl
          · have hDisF : ((node (r.stateAt (first + k)) (G.source e)).core.stopped ||
                (node (r.stateAt (first + k)) (G.source e)).finished) = false := Bool.eq_false_iff.mpr hDis
            simp only [hDisF, Bool.false_eq_true, ↓reduceIte]
            rcases p with ⟨ep, pay⟩
            cases pay with
            | work job => exact (hNoWorkRecv e' ⟨ep, .work job⟩ rfl job rfl).elim
            | finish => split_ifs <;> simp only [finishHere, le_rfl]
            | ack _ => split_ifs <;> exact le_rfl
      · rw [other_endpoint hStep hAct]

/-- Finite well-founded relation height bound: in any well-founded relation `R` on a
`Fintype` `α`, every element `x : α` has a chain-height `h < Fintype.card α` such that
`R x y → height y < height x`. -/
private lemma wf_finite_height {α : Type} [Fintype α] [DecidableEq α]
    (R : α → α → Prop) (hWf : WellFounded R) :
    ∃ rank : α → Nat, (∀ x, rank x < Fintype.card α) ∧ (∀ x y, R x y → rank y < rank x) := by
  classical
  -- Wait: `holdsCreditFor G s parent child` has `WellFounded (holdsCreditFor G s)`, meaning
  -- `Acc (holdsCreditFor G s) x` inducts on *ancestors* (`parent` before `child`)?
  -- CHECK DIRECTION!!
  -- In Lean, `WellFounded R` means `∀ x, Acc R x`, where `Acc.intro x (∀ y, R y x → Acc R y)`!
  -- So `R y x` means `y` is SMALLER than `x` (`y` is predecessor of `x`)!
  -- Let's check `CreditInvariant.acyclic`: `WellFounded (holdsCreditFor G s)`.
  -- If `holdsCreditFor G s parent child` means `parent` is smaller than `child`, then
  -- `Acc (holdsCreditFor G s) child` says `parent` is smaller than `child` — i.e., `root` is minimal,
  -- and there are NO infinite ascending chains `p0 → p1 → p2 → ...`?
  -- Wait: on a FINITE type `α`, `WellFounded R` is equivalent to `R` being acyclic (no cycle),
  -- which is ALSO equivalent to `WellFounded (flip R)` (the reverse relation)!
  -- Let's prove `∀ x, ∃ h < Fintype.card α, ...` directly for `flip R` (so `rank child < rank parent`!)
  -- using `Subgraph` / `Finset` reachability!
  have hNoCycle : ∀ x, ¬ Relation.TransGen R x x := by
    intro x hCyc
    have hAcc := hWf.apply x
    -- `Relation.TransGen R` is also `WellFounded` when `R` is `WellFounded`:
    exact (WellFounded.transGen hWf).irrefl.irrefl x hCyc
  -- Define `descendants x := Finset.univ.filter (fun y => Relation.TransGen R x y)`.
  -- Whenever `R x y`, `descendants y ⊂ descendants x` (strictly, since `y ∈ descendants x` and `y ∉ descendants y` by `hNoCycle`!),
  -- AND `x ∉ descendants x`, so `(descendants x).card < Fintype.card α`!!
  let desc : α → Finset α := fun x => Finset.univ.filter (fun y => Relation.TransGen R x y)
  refine ⟨fun x => (desc x).card, ?_, ?_⟩
  · intro x
    have hNotMem : x ∉ desc x := by simp [desc, hNoCycle x]
    have hSub : desc x ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr (fun h => hNotMem (h ▸ Finset.mem_univ x))
    exact Finset.card_lt_card hSub
  · intro x y hRxy
    have hSub : desc y ⊂ desc x := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz => ?_, fun hEq => ?_⟩
      · simp only [desc, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        exact Relation.TransGen.head hRxy hz
      · have hYInX : y ∈ desc x := by
          simp only [desc, Finset.mem_filter, Finset.mem_univ, true_and]
          exact Relation.TransGen.single hRxy
        rw [← hEq] at hYInX
        simp only [desc, Finset.mem_filter, Finset.mem_univ, true_and] at hYInX
        exact hNoCycle y hYInX
    exact Finset.card_lt_card hSub

/-- Step 4a (fixed at `mW`): every edge `e` that was NOT the reverse of `G.source e`'s
`engagedVia` at `mW` has `acks e = 0` and zero `.ack` packets on wire `e`. -/
private def NonReleaseAcksDrainedFrom (r : Path (Config Node Edge) (Act Node Edge))
    (G : Wiring Node Edge) (first mW m : Nat) : Prop :=
  mW ≤ m ∧
  ∀ e : Edge, (node (r.stateAt (first + mW)) (G.source e)).core.engagedVia ≠ some (G.reverse e) →
    (node (r.stateAt (first + m)) (G.source e)).core.acks e = 0 ∧
    ∀ p ∈ transit (r.stateAt (first + m)) e, ∀ fl, p.payload ≠ .ack fl

omit [Fintype Node] [Fintype Edge] in
private lemma nonReleaseAckEdge_mono {first length mW m1 m2 : Nat}
    (run : r.IsExecution (network G root width)) (noStops : NoStops r)
    (start : InBlock G root epoch old parents (r.stateAt first))
    (window : PhaseWindow r root epoch first length)
    (init : (Integrated.network G root (blockAt width epoch) old parents).initial
      (blockConfig epoch (r.stateAt first)))
    (oldExact : ∀ i d, old i = some d ↔ d ≤ (blockAt width epoch).base ∧ i ∈ frontier G root d)
    (parentsOnlyOld : ∀ i, old i = none → parents i = none)
    (hDr : AllWorkDrained G root width epoch old r first mW)
    (e : Edge) (hNotEng0 : (node (r.stateAt (first + mW)) (G.source e)).core.engagedVia ≠ some (G.reverse e))
    (hmW1 : mW ≤ m1) (h12 : m1 ≤ m2) (h2 : m2 ≤ length)
    (hAcks : (node (r.stateAt (first + m1)) (G.source e)).core.acks e = 0)
    (hWire : ∀ p ∈ transit (r.stateAt (first + m1)) e, ∀ fl, p.payload ≠ .ack fl) :
    (node (r.stateAt (first + m2)) (G.source e)).core.acks e = 0 ∧
    ∀ p ∈ transit (r.stateAt (first + m2)) e, ∀ fl, p.payload ≠ .ack fl := by
  have hNotEngAll : ∀ k, mW ≤ k → k ≤ length →
      (node (r.stateAt (first + k)) (G.source e)).core.engagedVia ≠ some (G.reverse e) := by
    intro k hk1 hk2
    induction k, hk1 using Nat.le_induction with
    | base => exact hNotEng0
    | succ k' hk' ih =>
      intro hEq
      exact ih (Nat.le_of_succ_le hk2)
        ((after_work_drained_step run noStops start window init oldExact parentsOnlyOld hDr hk' hk2).1 _ _ hEq)
  have hAcksAll : ∀ k, m1 ≤ k → k ≤ length →
      (node (r.stateAt (first + k)) (G.source e)).core.acks e = 0 := by
    intro k hk1 hk2
    induction k, hk1 using Nat.le_induction with
    | base => exact hAcks
    | succ k' hk' ih =>
      have hPrev := ih (Nat.le_of_succ_le hk2)
      have hLe := (after_work_drained_step run noStops start window init oldExact parentsOnlyOld hDr
        (hmW1.trans hk') hk2).2 e (hNotEngAll k' (hmW1.trans hk') (Nat.le_of_succ_le hk2))
      omega
  refine ⟨hAcksAll m2 h12 h2, ?_⟩
  induction m2, h12 using Nat.le_induction with
  | base => exact hWire
  | succ k hk ih =>
    have hPrev := ih (Nat.le_of_succ_le h2)
    intro p hp fl
    cases hEv : r.events.get? (first + k) with
    | none =>
      have hSt : r.stateAt (first + (k + 1)) = r.stateAt (first + k) := by
        simp [Path.stateAt, hEv]
      rw [hSt] at hp; exact hPrev p hp fl
    | some ev =>
      rcases ev with ⟨a, u⟩
      have hPost : r.stateAt (first + (k + 1)) = u := by
        simp [Path.stateAt, hEv]
      have hStep := run.2 _ _ _ hEv
      rw [hPost] at hp
      cases a with
      | invoke _ x => exact x.elim
      | internal _ _ | respond _ _ | stop _ =>
        rw [fifo_other_action' (e := e) hStep (fun _ => ⟨by simp, by simp⟩)] at hp; exact hPrev p hp fl
      | receive e' p' =>
        by_cases hEE : e' = e
        · subst hEE; exact hPrev p (by rw [fifo_received_head' hStep]; exact List.mem_cons_of_mem _ hp) fl
        · rw [fifo_other_action' hStep (fun _ => ⟨by simp, fun h => hEE (by injection h)⟩)] at hp; exact hPrev p hp fl
      | send e' p' =>
        by_cases hEE : e' = e
        · subst e'
          rw [fifo_appended' hStep] at hp
          rcases List.mem_append.mp hp with hO | hN
          · exact hPrev p hO fl
          · simp only [List.mem_singleton] at hN; subst hN
            intro hAckEq
            have hLoc := actor_step hStep
            change localStep G root width (G.source e) (node (r.stateAt (first + k)) (G.source e))
              (.send e p) (node u (G.source e)) at hLoc
            cases p with | mk ep pay =>
            simp only at hAckEq; subst hAckEq
            rcases hLoc with ⟨_, _, _, _, next, hIn, _⟩
            rcases hIn with ⟨_, _, hPos, _⟩
            have hZ := hAcksAll k hk (Nat.le_of_succ_le h2); omega
        · rw [fifo_other_action' hStep (fun _ => ⟨fun h => hEE (by injection h), by simp⟩)] at hp; exact hPrev p hp fl

/-- Single-epoch parallel critical-path deadline for `first + length` (poststate of root `.close`)! -/
theorem epoch_parallel_phase_close_bound {first length H_old : Nat} {ell wireD : ℝ≥0}
    (run : r.IsExecution (network G root width)) (noStops : NoStops r)
    (clock : r.Admissible (tasks G root width) bound time)
    (start : InBlock G root epoch old parents (r.stateAt first))
    (window : PhaseWindow r root epoch first length)
    (init : (Integrated.network G root (blockAt width epoch) old parents).initial
      (blockConfig epoch (r.stateAt first)))
    (oldExact : ∀ i d, old i = some d ↔ d ≤ (blockAt width epoch).base ∧ i ∈ frontier G root d)
    (oldParents : Integrated.OldParentsCorrect G old parents)
    (parentsOnlyOld : ∀ i, old i = none → parents i = none)
    (oldBounded : ∀ i d, old i = some d → d ≤ H_old)
    (posWidth : 0 < width)
    (wire : WireDeliveryCap r time wireD)
    (flush : WireFlushCap r time wireD)
    (workCap : ∀ e : Edge, ∃ b, bound ⟨.inl (G.source e), .inl ⟨e, rfl⟩⟩ = some b ∧ b.val ≤ ell)
    (ackCap : ∀ e : Edge, ∃ b, bound ⟨.inl (G.source e), .inr (.inl ⟨e, rfl⟩)⟩ = some b ∧ b.val ≤ ell)
    (beginCap : ∃ b, bound ⟨.inl root, .inr (.inr (.inr (.inl (.block .begin))))⟩ = some b ∧ b.val ≤ ell)
    (releaseCap : ∀ i : Node, ∃ b, bound ⟨.inl i, .inr (.inr (.inr (.inl (.block .release))))⟩ = some b ∧ b.val ≤ ell)
    (closeCap : ∃ b, bound ⟨.inl root, .inr (.inr (.inr (.inl .close)))⟩ = some b ∧ b.val ≤ ell)
    (hNotReported : ∀ m < length, (node (r.stateAt (first + m)) root).core.reported = false) :
    time (first + length) ≤ time first +
      ((ell + (H_old : ℝ≥0) * (ell + wireD)) +
       (width : ℝ≥0) * (((2 * width + 1 : Nat) : ℝ≥0) * ell + wireD) +
       (((2 * width + 1 : Nat) : ℝ≥0) * ell + wireD) +
       (((2 * width + 1 : Nat) : ℝ≥0) * ell + wireD) +
       (Fintype.card Node : ℝ≥0) * (((2 * width + 2 : Nat) : ℝ≥0) * ell + wireD) +
       ell) := by
  have oldWithin : ∀ i d, old i = some d → d ≤ (blockAt width epoch).base :=
    fun i d h => ((oldExact i d).mp h).1
  let T_search : ℝ≥0 := (time first + ell + (H_old : ℝ≥0) * (ell + wireD)) +
    (width : ℝ≥0) * (((2 * width + 1 : Nat) : ℝ≥0) * ell + wireD)
  let T_work : ℝ≥0 := T_search + (((2 * width + 1 : Nat) : ℝ≥0) * ell + wireD)
  let T_nonrel : ℝ≥0 := T_work + (((2 * width + 1 : Nat) : ℝ≥0) * ell + wireD)
  let T_goal : ℝ≥0 := time first +
    ((ell + (H_old : ℝ≥0) * (ell + wireD)) +
     (width : ℝ≥0) * (((2 * width + 1 : Nat) : ℝ≥0) * ell + wireD) +
     (((2 * width + 1 : Nat) : ℝ≥0) * ell + wireD) +
     (((2 * width + 1 : Nat) : ℝ≥0) * ell + wireD) +
     (Fintype.card Node : ℝ≥0) * (((2 * width + 2 : Nat) : ℝ≥0) * ell + wireD) +
     ell)
  have hT_nonrel_le : T_nonrel + (Fintype.card Node : ℝ≥0) * (((2 * width + 2 : Nat) : ℝ≥0) * ell + wireD) + ell = T_goal := by
    dsimp only [T_nonrel, T_work, T_search, T_goal]; ring
  -- Phase 1 + 2 + 3:
  have hWork := epoch_all_work_drained_by run noStops clock start window init oldExact oldParents
    parentsOnlyOld oldBounded posWidth wire flush workCap beginCap
  rcases hWork with hEnd | ⟨mW, hmWLe, hTimeW, hDrW⟩
  · change time (first + length) ≤ T_goal
    rw [← hT_nonrel_le]
    have hZ1 : T_work ≤ T_nonrel := le_add_of_nonneg_right zero_le
    have hZ2 : T_nonrel ≤ T_nonrel + (Fintype.card Node : ℝ≥0) * (((2 * width + 2 : Nat) : ℝ≥0) * ell + wireD) :=
      le_add_of_nonneg_right zero_le
    have hZ3 : T_nonrel + (Fintype.card Node : ℝ≥0) * (((2 * width + 2 : Nat) : ℝ≥0) * ell + wireD) ≤
        T_nonrel + (Fintype.card Node : ℝ≥0) * (((2 * width + 2 : Nat) : ℝ≥0) * ell + wireD) + ell :=
      le_add_of_nonneg_right zero_le
    exact hEnd.trans (hZ1.trans (hZ2.trans hZ3))
  -- Step 4a: drain all non-release acks (fixed at `mW`) within `+ (2 * width + 1) * ell + wireD`:
  let T_ackBuf : ℝ≥0 := T_work + ((2 * width + 1 : Nat) : ℝ≥0) * ell
  have hBaseNonrel : time first ≤ T_nonrel := by
    have h0 : time first ≤ time (first + mW) := clock.mono (Nat.le_add_right _ _)
    exact (h0.trans hTimeW).trans (le_add_of_nonneg_right (by positivity))
  have hNotEngAll : ∀ e k, mW ≤ k → k ≤ length →
      (node (r.stateAt (first + mW)) (G.source e)).core.engagedVia ≠ some (G.reverse e) →
      (node (r.stateAt (first + k)) (G.source e)).core.engagedVia ≠ some (G.reverse e) := by
    intro e k hk1 hk2 h0
    induction k, hk1 using Nat.le_induction with
    | base => exact h0
    | succ k' hk' ih =>
      intro hEq
      exact ih (Nat.le_of_succ_le hk2)
        ((after_work_drained_step run noStops start window init oldExact parentsOnlyOld hDrW hk' hk2).1 _ _ hEq)
  have hEachNonrel : ∀ e : Edge,
      (node (r.stateAt (first + mW)) (G.source e)).core.engagedVia ≠ some (G.reverse e) →
      ByCutoff time first length T_nonrel
        (fun m => mW ≤ m ∧ (node (r.stateAt (first + m)) (G.source e)).core.acks e = 0 ∧
          ∀ p ∈ transit (r.stateAt (first + m)) e, ∀ fl, p.payload ≠ .ack fl) := by
    intro e hNotEng0
    have hBnd := (epoch_port_traffic_bounds run noStops start window init oldWithin posWidth e).2.2.1
    obtain ⟨m1, hmW1, hm1Le, hTime1, hRes1⟩ :=
      epoch_ack_port_empty_by run noStops clock start window hmWLe e hBnd (ackCap e)
    have hTime1Bnd : time (first + m1) ≤ T_ackBuf := by
      have hSub : ((2 * width + 1 - epochAckSendsOn r first e mW : Nat) : ℝ≥0) ≤
          ((2 * width + 1 : Nat) : ℝ≥0) := by exact_mod_cast Nat.sub_le (2 * width + 1) _
      calc time (first + m1)
          ≤ time (first + mW) + ((2 * width + 1 - epochAckSendsOn r first e mW : Nat) : ℝ≥0) * ell := hTime1
        _ ≤ time (first + mW) + ((2 * width + 1 : Nat) : ℝ≥0) * ell :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right hSub zero_le)
        _ ≤ T_ackBuf := add_le_add hTimeW le_rfl
    rcases hRes1 with rfl | hAck0
    · exact Or.inl (hTime1Bnd.trans (by
        have hEqN : T_nonrel = T_ackBuf + wireD := by dsimp only [T_ackBuf, T_nonrel]; ring
        rw [hEqN]; exact le_add_of_nonneg_right zero_le))
    · -- Now `acks e = 0` at `m1`, and stays `0` forever up to `length`, so no `.ack` is sent in `[first + m1, first + length)`!
      have hAckStay0 : ∀ k, m1 ≤ k → k ≤ length → (node (r.stateAt (first + k)) (G.source e)).core.acks e = 0 := by
        intro k hk1 hk2
        induction k, hk1 using Nat.le_induction with
        | base => exact hAck0
        | succ k' hk' ih =>
          have hP := ih (Nat.le_of_succ_le hk2)
          have hLe := (after_work_drained_step run noStops start window init oldExact parentsOnlyOld hDrW
            (hmW1.trans hk') hk2).2 e (hNotEngAll e k' (hmW1.trans hk') (Nat.le_of_succ_le hk2) hNotEng0)
          omega
      let isAckPkt : Packet → Bool := fun p => match p.payload with | .ack _ => true | _ => false
      have hNoNewAck : ∀ k, first + m1 ≤ k → k < first + length → ∀ p u,
          r.events.get? k = some (.send e p, u) → isAckPkt p = false := by
        intro k h1 h2 p u hEvK
        cases hP : p.payload with
        | work _ | finish => simp [isAckPkt, hP]
        | ack fl =>
          exfalso
          have hLoc := actor_step (run.2 k (.send e p) u hEvK)
          change localStep G root width (G.source e) (node (r.stateAt k) (G.source e))
            (.send e p) (node u (G.source e)) at hLoc
          cases p with | mk ep pay =>
          simp only at hP; subst hP
          rcases hLoc with ⟨_, _, _, _, next, hIn, _⟩
          rcases hIn with ⟨_, _, hPos, _⟩
          have hZ := hAckStay0 (k - first) (by omega) (by omega)
          rw [show first + (k - first) = k by omega] at hZ; omega
      have hD := wire_filter_drained_by clock flush hm1Le e isAckPkt hNoNewAck
      refine byCutoff_imp (fun m hm hM => ⟨hmW1.trans hM.1, hAckStay0 m hM.1 hm, fun p hp fl hEq => ?_⟩)
        (byCutoff_mono_time (by
          calc time (first + m1) + wireD ≤ T_ackBuf + wireD := add_le_add hTime1Bnd le_rfl
            _ = T_nonrel := by dsimp only [T_ackBuf, T_nonrel]; ring) hD)
      have hF := hM.2 p hp; simp [isAckPkt, hEq] at hF
  have hAllNonrel := byCutoff_forall_pred_monotone hBaseNonrel
    (fun e => (node (r.stateAt (first + mW)) (G.source e)).core.engagedVia ≠ some (G.reverse e))
    (fun e m => mW ≤ m ∧ (node (r.stateAt (first + m)) (G.source e)).core.acks e = 0 ∧
      ∀ p ∈ transit (r.stateAt (first + m)) e, ∀ fl, p.payload ≠ .ack fl)
    (fun e hNE m1 m2 h12 h2 h => ⟨h.1.trans h12,
      nonReleaseAckEdge_mono run noStops start window init oldExact parentsOnlyOld hDrW e hNE h.1 h12 h2 h.2.1 h.2.2⟩)
    hEachNonrel
  rcases hAllNonrel with hEnd | ⟨mNR0, hmNR0Le, hTimeNR0, hNR0⟩
  · change time (first + length) ≤ T_goal
    rw [← hT_nonrel_le]
    have hZ2 : T_nonrel ≤ T_nonrel + (Fintype.card Node : ℝ≥0) * (((2 * width + 2 : Nat) : ℝ≥0) * ell + wireD) :=
      le_add_of_nonneg_right zero_le
    have hZ3 : T_nonrel + (Fintype.card Node : ℝ≥0) * (((2 * width + 2 : Nat) : ℝ≥0) * ell + wireD) ≤
        T_nonrel + (Fintype.card Node : ℝ≥0) * (((2 * width + 2 : Nat) : ℝ≥0) * ell + wireD) + ell :=
      le_add_of_nonneg_right zero_le
    exact hEnd.trans (hZ2.trans hZ3)
  let mNR := max mW mNR0
  have hmWNR : mW ≤ mNR := le_max_left _ _
  have hmNR0NR : mNR0 ≤ mNR := le_max_right _ _
  have hmNRLe : mNR ≤ length := max_le hmWLe hmNR0Le
  have hTimeNR : time (first + mNR) ≤ T_nonrel := by
    rcases le_total mW mNR0 with h | h
    · rw [show mNR = mNR0 from max_eq_right h]; exact hTimeNR0
    · rw [show mNR = mW from max_eq_left h]
      exact hTimeW.trans (le_add_of_nonneg_right (by positivity))
  have hNR : ∀ m, mNR ≤ m → m ≤ length → NonReleaseAcksDrainedFrom r G first mW m := by
    intro m hm1 hm2
    refine ⟨hmWNR.trans hm1, fun e hNE => ?_⟩
    have h0 := hNR0 e hNE
    exact nonReleaseAckEdge_mono run noStops start window init oldExact parentsOnlyOld hDrW e hNE
      h0.1 (hmNR0NR.trans hm1) hm2 h0.2.1 h0.2.2
  -- Step 4b: DAG-height release & parent-ack convergecast using `CreditInvariant.acyclic` at `mW`!
  obtain ⟨path, pathRun, pathNoStops, pathStates, _⟩ := actual_phase_execution run noStops start window init
  have hCredW := Integrated.actual_credits pathRun pathNoStops mW
  obtain ⟨rank, hRankLt, hRankDec⟩ := wf_finite_height
    (Integrated.holdsCreditFor G (path.stateAt mW)) hCredW.acyclic
  -- Helper: connect physical `engagedVia` at `m ≤ length` to `path.stateAt m`:
  have hCoreAt : ∀ m ≤ length, ∀ i,
      (node (r.stateAt (first + m)) i).core.engagedVia = (Integrated.node (path.stateAt m) i).engagedVia := by
    intro m hm i
    rw [pathStates m hm]
    simp only [Integrated.node, blockConfig, phaseView]
    split_ifs with hLt
    · have hDr := (actual_phase_interval run noStops start window m hm).dormant i hLt
      simp only [reset]
      exact hDr.1
    · rfl
  have hRootNever : ∀ t, (Integrated.node (path.stateAt t) root).engagedVia = none := by
    intro t; induction t with
    | zero =>
      have h0 := pathStates 0 (Nat.zero_le _); simp only [Nat.add_zero] at h0; rw [h0]
      have hI : Integrated.node (blockConfig epoch (r.stateAt first)) root =
          Integrated.makeInitial G old parents root := init (.inl root)
      rw [hI]; rfl
    | succ t' iht =>
      cases hEvP : path.events.get? t' with
      | none => simpa [Path.stateAt, hEvP] using iht
      | some evP =>
        rcases evP with ⟨aP, uP⟩
        have hPP : path.stateAt (t' + 1) = uP := by simp [Path.stateAt, hEvP]
        rw [hPP]
        have hPartP : Participates (Integrated.process G root (blockAt width epoch) old parents root)
            (Integrated.node (path.stateAt t') root) aP (Integrated.node uP root) :=
          (pathRun.2 _ _ _ hEvP).2 (.inl root)
        unfold Participates at hPartP; split at hPartP
        · rw [show Integrated.node uP root = _ from hPartP]; exact iht
        · cases aP with
          | invoke _ x => exact x.elim
          | stop _ => rcases hPartP with ⟨_, hE⟩; rw [show Integrated.node uP root = _ from hE]; exact iht
          | respond _ x => cases x; rcases hPartP with ⟨_, _, _, _, _, _, hE⟩; rw [show Integrated.node uP root = _ from hE]; exact iht
          | internal _ c =>
            cases c with
            | begin => rcases hPartP with ⟨_, _, _, _, hE⟩; rw [show Integrated.node uP root = _ from hE]; unfold Integrated.activate; split_ifs <;> exact iht
            | release => rcases hPartP with ⟨_, hNe, _⟩; exact (hNe rfl).elim
          | send _ f =>
            cases f with
            | acknowledgment => rcases hPartP with ⟨_, _, _, hE⟩; rw [show Integrated.node uP root = _ from hE]; exact iht
            | work job =>
              cases job with
              | wake _ => rcases hPartP with ⟨_, _, _, _, _, hE⟩; rw [show Integrated.node uP root = _ from hE]; exact iht
              | search _ => rcases hPartP with ⟨_, _, _, _, _, hE⟩; rw [show Integrated.node uP root = _ from hE]; exact iht
              | register _ => rcases hPartP with ⟨_, _, _, _, _, hE⟩; rw [show Integrated.node uP root = _ from hE]; exact iht
          | receive eR f =>
            cases f with
            | acknowledgment => rcases hPartP with ⟨_, hE⟩; rw [show Integrated.node uP root = _ from hE]; exact iht
            | work job =>
              rcases hPartP with ⟨_, hE⟩; rw [show Integrated.node uP root = _ from hE]
              unfold Integrated.receiveWork; split_ifs
              · exact iht
              · have hER : ∀ st : Integrated.LocalState Edge, st.engagedVia = none →
                    (Integrated.engageOrAck G root root eR st).engagedVia = none := by
                  intro st hNone; unfold Integrated.engageOrAck; simp [hNone]
                cases job with
                | register _ => exact hER _ (by simp [Integrated.perform, iht])
                | search _ => exact hER _ (by simp [Integrated.perform, iht])
                | wake _ =>
                  apply hER
                  simp only [Integrated.perform]
                  split_ifs <;> (try unfold Integrated.activate; try split_ifs) <;> exact iht
  -- Define monotone `NodeCleared i m`:
  -- `mNR ≤ m`, `i ≠ root → engagedVia = none`, and if `engagedVia` at `mW` was `some eP`, then
  -- `acks (rev eP) = 0` and zero `.ack` on wire `rev eP`.
  let NodeCleared : Node → Nat → Prop := fun i m =>
    mNR ≤ m ∧
    (i ≠ root → (node (r.stateAt (first + m)) i).core.engagedVia = none) ∧
    (∀ eP, (node (r.stateAt (first + mW)) i).core.engagedVia = some eP →
      i ≠ root →
      (node (r.stateAt (first + m)) i).core.acks (G.reverse eP) = 0 ∧
      ∀ p ∈ transit (r.stateAt (first + m)) (G.reverse eP), ∀ fl, p.payload ≠ .ack fl)
  have hNodeClearedMono : ∀ i m1 m2, m1 ≤ m2 → m2 ≤ length → NodeCleared i m1 → NodeCleared i m2 := by
    intro i m1 m2 h12 h2 h1
    have hEngNone : ∀ k, m1 ≤ k → k ≤ length → i ≠ root →
        (node (r.stateAt (first + k)) i).core.engagedVia = none := by
      intro k hk1 hk2 hNeR
      cases hE : (node (r.stateAt (first + k)) i).core.engagedVia with
      | none => rfl
      | some e0 =>
        exfalso
        have hBack : ∀ t, m1 ≤ t → t ≤ k → (node (r.stateAt (first + t)) i).core.engagedVia = some e0 := by
          intro t ht1 htk
          have hDiff : ∀ d, t + d = k → (node (r.stateAt (first + t)) i).core.engagedVia = some e0 := by
            intro d
            induction d generalizing t with
            | zero => intro h; rw [show t = k by omega]; exact hE
            | succ d' ihd =>
              intro h
              have hNext := ihd (t + 1) (by omega) (by omega) (by omega)
              exact (after_work_drained_step run noStops start window init oldExact parentsOnlyOld hDrW
                (hmWNR.trans (h1.1.trans ht1)) (by omega)).1 i e0 hNext
          exact hDiff (k - t) (by omega)
        have hAt1 := hBack m1 le_rfl hk1
        rw [h1.2.1 hNeR] at hAt1; cases hAt1
    refine ⟨h1.1.trans h12, hEngNone m2 h12 h2, fun eP hEngW hNeR => ?_⟩
    have hAcksStay0 : ∀ k, m1 ≤ k → k ≤ length →
        (node (r.stateAt (first + k)) i).core.acks (G.reverse eP) = 0 := by
      intro k hk1 hk2
      induction k, hk1 using Nat.le_induction with
      | base => exact (h1.2.2 eP hEngW hNeR).1
      | succ k' hk' ih =>
        have hPrev := ih (Nat.le_of_succ_le hk2)
        have hTgtEP : G.target eP = i := by
          have hInc := hCredW.incoming i eP
          rw [← hCoreAt mW hmWLe i] at hInc; exact hInc hEngW
        have hSrcRev : G.source (G.reverse eP) = i := by rw [G.source_reverse, hTgtEP]
        have hNotEngK : (node (r.stateAt (first + k')) (G.source (G.reverse eP))).core.engagedVia ≠
            some (G.reverse (G.reverse eP)) := by
          rw [hSrcRev, hEngNone k' hk' (Nat.le_of_succ_le hk2) hNeR]; simp
        have hLe := (after_work_drained_step run noStops start window init oldExact parentsOnlyOld hDrW
          (hmWNR.trans (h1.1.trans hk')) hk2).2 (G.reverse eP) hNotEngK
        rw [hSrcRev] at hLe; omega
    refine ⟨hAcksStay0 m2 h12 h2, ?_⟩
    induction m2, h12 using Nat.le_induction with
    | base => exact (h1.2.2 eP hEngW hNeR).2
    | succ k hk ih =>
      have hPrev := ih (Nat.le_of_succ_le h2)
      intro p hp fl
      cases hEv : r.events.get? (first + k) with
      | none =>
        have hSt : r.stateAt (first + (k + 1)) = r.stateAt (first + k) := by
          simp [Path.stateAt, hEv]
        rw [hSt] at hp; exact hPrev p hp fl
      | some ev =>
        rcases ev with ⟨a, u⟩
        have hPost : r.stateAt (first + (k + 1)) = u := by
          simp [Path.stateAt, hEv]
        have hStep := run.2 _ _ _ hEv
        rw [hPost] at hp
        cases a with
        | invoke _ x => exact x.elim
        | internal _ _ | respond _ _ | stop _ =>
          rw [fifo_other_action' (e := G.reverse eP) hStep (fun _ => ⟨by simp, by simp⟩)] at hp; exact hPrev p hp fl
        | receive e' p' =>
          by_cases hEE : e' = G.reverse eP
          · subst hEE; exact hPrev p (by rw [fifo_received_head' hStep]; exact List.mem_cons_of_mem _ hp) fl
          · rw [fifo_other_action' hStep (fun _ => ⟨by simp, fun h => hEE (by injection h)⟩)] at hp; exact hPrev p hp fl
        | send e' p' =>
          by_cases hEE : e' = G.reverse eP
          · subst hEE
            rw [fifo_appended' hStep] at hp
            rcases List.mem_append.mp hp with hO | hN
            · exact hPrev p hO fl
            · simp only [List.mem_singleton] at hN; subst hN
              intro hAckEq
              have hTgtEP : G.target eP = i := by
                have hInc := hCredW.incoming i eP
                rw [← hCoreAt mW hmWLe i] at hInc; exact hInc hEngW
              have hSrcRev : G.source (G.reverse eP) = i := by rw [G.source_reverse, hTgtEP]
              have hLoc := actor_step hStep
              change localStep G root width (G.source (G.reverse eP))
                (node (r.stateAt (first + k)) (G.source (G.reverse eP)))
                (.send (G.reverse eP) p) (node u (G.source (G.reverse eP))) at hLoc
              cases p with | mk ep pay =>
              simp only at hAckEq; subst hAckEq; rw [hSrcRev] at hLoc
              rcases hLoc with ⟨_, _, _, _, next, hIn, _⟩
              rcases hIn with ⟨_, _, hPos, _⟩
              have hZ := hAcksStay0 k hk (Nat.le_of_succ_le h2); omega
          · rw [fifo_other_action' hStep (fun _ => ⟨fun h => hEE (by injection h), by simp⟩)] at hp; exact hPrev p hp fl
  -- Key helper: if all `holdsCreditFor`-children of `i` (at `mW`) satisfy `NodeCleared` at `m ≥ mNR`,
  -- then `Integrated.ready G i (node (r.stateAt (first + m)) i).core` holds!
  have hReadyOfChildren : ∀ m, mNR ≤ m → m ≤ length → ∀ i,
      (∀ c, Integrated.holdsCreditFor G (path.stateAt mW) i c → NodeCleared c m) →
      Integrated.ready G i (node (r.stateAt (first + m)) i).core := by
    intro m hm1 hm2 i hChCleared
    have hDrM := allWorkDrained_mono run noStops start window init oldExact parentsOnlyOld (hmWNR.trans hm1) hm2 hDrW
    have hNRM := hNR m hm1 hm2
    have hCredM := Integrated.actual_credits pathRun pathNoStops m
    intro e hSrc
    have hBZ := hDrM.2.1 e
    rw [hSrc] at hBZ
    have hWkZ : (node (r.stateAt (first + m)) i).core.wakePending e = false ∧
        (node (r.stateAt (first + m)) i).core.search.work.pending e = [] ∧
        (node (r.stateAt (first + m)) i).core.registrationPending e = [] := by
      unfold workBufferLen at hBZ
      refine ⟨?_, List.eq_nil_of_length_eq_zero (by omega), List.eq_nil_of_length_eq_zero (by omega)⟩
      cases hW : (node (r.stateAt (first + m)) i).core.wakePending e <;> simp [hW] at hBZ ⊢
    refine ⟨hWkZ.1, hWkZ.2.1, hWkZ.2.2, ?_⟩
    -- Prove `outstanding e = 0` via `hCredM.balanced e`!
    have hBal := hCredM.balanced e
    rw [pathStates m hm2] at hBal
    -- If `i` is dormant (`epoch < epoch`), `outstanding e = 0` directly from `InBlock.dormant`!
    by_cases hEpI : (node (r.stateAt (first + m)) i).epoch = epoch
    · have hOutEq : (Integrated.node (blockConfig epoch (r.stateAt (first + m))) (G.source e)).outstanding e =
          (node (r.stateAt (first + m)) i).core.outstanding e := by
        rw [hSrc]; simp [Integrated.node, blockConfig, phaseView, hEpI]
      rw [hOutEq] at hBal
      rw [hBal]; unfold Integrated.credit
      -- Show all 4 summands of `Integrated.credit` are 0!
      have hTerm1 : (Integrated.transit (blockConfig epoch (r.stateAt (first + m))) e).countP Integrated.isWork = 0 := by
        rw [List.countP_eq_zero]
        intro f hf
        change f ∈ (transit (r.stateAt (first + m)) e).filterMap (fun p => blockFrame p.payload) at hf
        obtain ⟨p, hp, hEqF⟩ := List.mem_filterMap.mp hf
        cases hP : p.payload with
        | work job => exact (hDrM.2.2 e p hp job hP).elim
        | ack _ => simp [blockFrame, hP] at hEqF; subst hEqF; simp [Integrated.isWork]
        | finish => simp [blockFrame, hP] at hEqF
      have hTgtNotEngM : (node (r.stateAt (first + m)) (G.target e)).core.engagedVia ≠ some e := by
        intro hEngM
        -- Back-propagate `engagedVia = some e` from `m` to `mW`!
        have hEngW : (node (r.stateAt (first + mW)) (G.target e)).core.engagedVia = some e := by
          have hLoop : ∀ t, mW ≤ t → t ≤ m →
              (node (r.stateAt (first + t)) (G.target e)).core.engagedVia = some e →
              (node (r.stateAt (first + mW)) (G.target e)).core.engagedVia = some e := by
            intro t ht1 htm
            induction t, ht1 using Nat.le_induction with
            | base => exact id
            | succ t' ht' iht =>
              intro hE'
              exact iht (by omega) ((after_work_drained_step run noStops start window init oldExact parentsOnlyOld hDrW
                ht' (by omega)).1 (G.target e) e hE')
          exact hLoop m (hmWNR.trans hm1) le_rfl hEngM
        have hHC : Integrated.holdsCreditFor G (path.stateAt mW) i (G.target e) :=
          ⟨e, hSrc, by rw [← hCoreAt mW hmWLe (G.target e)]; exact hEngW⟩
        have hTgtNeR : G.target e ≠ root := by
          intro hR
          have hR0 := hRootNever mW
          rw [← hCoreAt mW hmWLe root, ← hR, hEngW] at hR0; cases hR0
        have hCl := (hChCleared (G.target e) hHC).2.1 hTgtNeR
        rw [hCl] at hEngM; cases hEngM
      have hTerm2 : (if (Integrated.node (blockConfig epoch (r.stateAt (first + m))) (G.target e)).engagedVia = some e then 1 else 0) = 0 := by
        rw [← pathStates m hm2, ← hCoreAt m hm2 (G.target e)]
        simp [hTgtNotEngM]
      -- Terms 3 & 4 (`acks (G.reverse e)` and `.ack` on wire `G.reverse e`):
      -- Split on whether `(node (r.stateAt (first + mW)) (G.target e)).core.engagedVia = some e`!
      have hTerm34 : (node (r.stateAt (first + m)) (G.target e)).core.acks (G.reverse e) = 0 ∧
          ∀ p ∈ transit (r.stateAt (first + m)) (G.reverse e), ∀ fl, p.payload ≠ .ack fl := by
        by_cases hEngW : (node (r.stateAt (first + mW)) (G.target e)).core.engagedVia = some e
        · have hHC : Integrated.holdsCreditFor G (path.stateAt mW) i (G.target e) :=
            ⟨e, hSrc, by rw [← hCoreAt mW hmWLe (G.target e)]; exact hEngW⟩
          have hTgtNeR : G.target e ≠ root := by
            intro hR
            have hR0 := hRootNever mW
            rw [← hCoreAt mW hmWLe root, ← hR, hEngW] at hR0; cases hR0
          exact (hChCleared (G.target e) hHC).2.2 e hEngW hTgtNeR
        · have hSrcRev : G.source (G.reverse e) = G.target e := G.source_reverse e
          have hNRRes := hNRM.2 (G.reverse e) (by rw [hSrcRev, G.reverse_reverse]; exact hEngW)
          rw [hSrcRev] at hNRRes; exact hNRRes
      have hTerm3 : (Integrated.node (blockConfig epoch (r.stateAt (first + m))) (G.target e)).acks (G.reverse e) = 0 := by
        simp only [Integrated.node, blockConfig, phaseView]
        split_ifs
        · simp [reset]
        · exact hTerm34.1
      have hTerm4 : (Integrated.transit (blockConfig epoch (r.stateAt (first + m))) (G.reverse e)).countP Integrated.isAck = 0 := by
        rw [List.countP_eq_zero]
        intro f hf
        change f ∈ (transit (r.stateAt (first + m)) (G.reverse e)).filterMap (fun p => blockFrame p.payload) at hf
        obtain ⟨p, hp, hEqF⟩ := List.mem_filterMap.mp hf
        cases hP : p.payload with
        | ack fl => exact (hTerm34.2 p hp fl hP).elim
        | work _ => simp [blockFrame, hP] at hEqF; subst hEqF; simp [Integrated.isAck]
        | finish => simp [blockFrame, hP] at hEqF
      omega
    · have hLt : (node (r.stateAt (first + m)) i).epoch < epoch :=
        lt_of_le_of_ne ((actual_phase_interval run noStops start window m hm2).epochBound i) hEpI
      exact ((actual_phase_interval run noStops start window m hm2).dormant i hLt).2.1 e hSrc |>.2.2.2
  -- Now prove by induction on `h : Nat` that every non-root `i` with `rank i < h` satisfies
  -- `NodeCleared i` by `T_nonrel + h * ((2 * width + 2) * ell + wireD)`!
  have hRankCleared : ∀ h : Nat, ∀ i : Node, i ≠ root → rank i < h →
      ByCutoff time first length
        (T_nonrel + (h : ℝ≥0) * (((2 * width + 2 : Nat) : ℝ≥0) * ell + wireD))
        (NodeCleared i) := by
    intro h
    induction h with
    | zero => intro _ _ hLt; omega
    | succ h' ih =>
      intro i hNeR hRankLtH
      let T_prev : ℝ≥0 := T_nonrel + (h' : ℝ≥0) * (((2 * width + 2 : Nat) : ℝ≥0) * ell + wireD)
      have hBasePrev : time first ≤ T_prev := hBaseNonrel.trans (le_add_of_nonneg_right (by positivity))
      -- All `holdsCreditFor`-children `c` of `i` at `mW` have `rank c < rank i ≤ h'` (and `c ≠ root`)!
      have hChildren : ByCutoff time first length T_prev
          (fun m => ∀ c, Integrated.holdsCreditFor G (path.stateAt mW) i c → NodeCleared c m) := by
        apply byCutoff_forall_pred_monotone hBasePrev
          (fun c => Integrated.holdsCreditFor G (path.stateAt mW) i c)
          NodeCleared
          (fun c _ m1 m2 h12 h2 hC => hNodeClearedMono c m1 m2 h12 h2 hC)
        intro c hHC
        have hCNeR : c ≠ root := by
          intro hR
          rcases hHC with ⟨e0, _, hEngR⟩
          rw [hR, hRootNever mW] at hEngR; cases hEngR
        exact ih c hCNeR (Nat.lt_of_lt_of_le (hRankDec i c hHC) (Nat.lt_succ_iff.mp hRankLtH))
      rcases hChildren with hEnd | ⟨mC0, hmC0Le, hTimeC0, hCh0⟩
      · exact Or.inl (hEnd.trans (by
          have hEq : T_nonrel + ((h' + 1 : Nat) : ℝ≥0) * (((2 * width + 2 : Nat) : ℝ≥0) * ell + wireD) =
              T_prev + (((2 * width + 2 : Nat) : ℝ≥0) * ell + wireD) := by dsimp only [T_prev]; push_cast; ring
          rw [hEq]; exact le_add_of_nonneg_right zero_le))
      let mC := max mNR mC0
      have hmNRC : mNR ≤ mC := le_max_left _ _
      have hmC0C : mC0 ≤ mC := le_max_right _ _
      have hmCLe : mC ≤ length := max_le hmNRLe hmC0Le
      have hTimeC : time (first + mC) ≤ T_prev := by
        rcases le_total mNR mC0 with h | h
        · rw [show mC = mC0 from max_eq_right h]; exact hTimeC0
        · rw [show mC = mNR from max_eq_left h]
          exact hTimeNR.trans (le_add_of_nonneg_right (by positivity))
      have hChC : ∀ c, Integrated.holdsCreditFor G (path.stateAt mW) i c → NodeCleared c mC :=
        fun c hHC => hNodeClearedMono c mC0 mC hmC0C hmCLe (hCh0 c hHC)
      -- Step 1: within `+ ell`, `i` has `engagedVia = none`!
      have hDisengagedBy : ByCutoff time first length (T_prev + ell)
          (fun m => mC ≤ m ∧ (node (r.stateAt (first + m)) i).core.engagedVia = none) := by
        cases hEngC : (node (r.stateAt (first + mC)) i).core.engagedVia with
        | none => exact Or.inr ⟨mC, hmCLe, hTimeC.trans (le_add_of_nonneg_right zero_le), le_rfl, hEngC⟩
        | some eP =>
          obtain ⟨bDur, hbEq, hbLe⟩ := releaseCap i
          let localTask : Task G i := .inr (.inr (.inr (.inl (.block .release))))
          let cTask : (tasks G root width).Task := ⟨.inl i, localTask⟩
          have mkRelEn : ∀ m, mC ≤ m → m ≤ length →
              (node (r.stateAt (first + m)) i).core.engagedVia = some eP →
              (tasks G root width).Enabled cTask (r.stateAt (first + m)) := by
            intro m hmCm hmLe hEngM
            have hInM := actual_phase_interval run noStops start window m hmLe
            have hReadyM := hReadyOfChildren m (hmNRC.trans hmCm) hmLe i
              (fun c hHC => hNodeClearedMono c mC m hmCm hmLe (hChC c hHC))
            let s := r.stateAt (first + m)
            let family := PointToPoint.localTasks (endpoints G root width) (processTasks G root width)
            let nextCore : Integrated.LocalState Edge :=
              {(node s i).core with
                engagedVia := none
                acks := Function.update (node s i).core.acks (G.reverse eP) ((node s i).core.acks (G.reverse eP) + 1)}
            exact (family_task_enabled_iff (PointToPoint.compatible (endpoints G root width)) family
              s (.inl i) localTask).mpr
              ⟨.internal i (.block .release), {node s i with core := nextCore},
                by simp [family, PointToPoint.localTasks, processTasks, taskOf, localTask],
                ⟨rfl, hInM.unfinished i, nextCore, ⟨rfl, hNeR, hInM.running i, hReadyM, eP, hEngM, rfl⟩, rfl⟩⟩
          obtain ⟨j, hge, ⟨act, u, hEvJ, hOr⟩, hTimeJ⟩ :=
            clock.wait cTask (first + mC) bDur hbEq (mkRelEn mC le_rfl hmCLe hEngC)
          have hTimeEll : time (j + 1) ≤ T_prev + ell :=
            (hTimeJ.trans (add_le_add le_rfl hbLe)).trans (add_le_add hTimeC le_rfl)
          by_cases hOut : first + length ≤ j + 1
          · exact Or.inl ((clock.mono hOut).trans hTimeEll)
          · push Not at hOut
            let m1 := j + 1 - first
            have hm1Eq : first + m1 = j + 1 := by omega
            have hm1Le : m1 ≤ length := by omega
            rcases hOr with hMem | hDis
            · change taskOf G i act = some localTask at hMem
              cases act with
              | internal i' cmd =>
                by_cases hi' : i' = i
                · subst i'
                  cases cmd with
                  | block bc =>
                    cases bc with
                    | release =>
                      have hLoc := actor_step (run.2 j (.internal i (.block .release)) u hEvJ)
                      change localStep G root width i (node (r.stateAt j) i) (.internal i (.block .release)) (node u i) at hLoc
                      rcases hLoc with ⟨_, _, nextCore, ⟨_, _, _, _, _, _, hNC⟩, hEqU⟩
                      have hPost : r.stateAt (j + 1) = u := by simp [Path.stateAt, hEvJ]
                      exact Or.inr ⟨m1, hm1Le, hm1Eq.symm ▸ hTimeEll, by omega, by rw [hm1Eq, hPost, hEqU]; simp [hNC]⟩
                    | begin => simp [taskOf, localTask] at hMem
                  | close | advance | finish => simp [taskOf, localTask] at hMem
                · simp [taskOf, hi', localTask] at hMem
              | send e' p' =>
                rcases p' with ⟨_, pay'⟩
                cases pay' <;> (unfold taskOf at hMem; simp [localTask] at hMem)
              | receive _ _ | respond _ _ | stop _ => unfold taskOf at hMem; simp [localTask] at hMem
              | invoke _ x => exact x.elim
            · rw [← Path.poststate hEvJ] at hDis
              cases hEng1 : (node (r.stateAt (first + m1)) i).core.engagedVia with
              | none => exact Or.inr ⟨m1, hm1Le, hm1Eq.symm ▸ hTimeEll, by omega, hEng1⟩
              | some e1 =>
                exfalso
                have hEqEP : e1 = eP := by
                  have hLoop : ∀ t, mC ≤ t → t ≤ m1 →
                      (node (r.stateAt (first + t)) i).core.engagedVia = some e1 →
                      (node (r.stateAt (first + mC)) i).core.engagedVia = some e1 := by
                    intro t ht1 htm
                    induction t, ht1 using Nat.le_induction with
                    | base => exact id
                    | succ t' ht' iht =>
                      intro hE'
                      exact iht (by omega) ((after_work_drained_step run noStops start window init oldExact parentsOnlyOld hDrW
                        (hmWNR.trans (hmNRC.trans ht')) (by omega)).1 i e1 hE')
                  have hAtC := hLoop m1 (by omega) le_rfl hEng1
                  rw [hEngC] at hAtC; exact Option.some.inj hAtC.symm
                subst hEqEP
                exact hDis (hm1Eq ▸ mkRelEn m1 (by omega) hm1Le hEng1)
      rcases hDisengagedBy with hEnd | ⟨mR, hmRLe, hTimeR, hmCR, hEngNoneR⟩
      · exact Or.inl (hEnd.trans (by
          have hEq : T_nonrel + ((h' + 1 : Nat) : ℝ≥0) * (((2 * width + 2 : Nat) : ℝ≥0) * ell + wireD) =
              (T_prev + ell) + (((2 * width + 1 : Nat) : ℝ≥0) * ell + wireD) := by dsimp only [T_prev]; push_cast; ring
          rw [hEq]; exact le_add_of_nonneg_right zero_le))
      -- Step 2: if `(node (r.stateAt (first + mW)) i).core.engagedVia = some eP`, drain `acks (rev eP)` + wire `rev eP`
      -- within `+ (2 * width + 1) * ell + wireD`!
      cases hEngW : (node (r.stateAt (first + mW)) i).core.engagedVia with
      | none =>
        refine Or.inr ⟨mR, hmRLe, hTimeR.trans (by
          have hEq : T_nonrel + ((h' + 1 : Nat) : ℝ≥0) * (((2 * width + 2 : Nat) : ℝ≥0) * ell + wireD) =
              (T_prev + ell) + (((2 * width + 1 : Nat) : ℝ≥0) * ell + wireD) := by dsimp only [T_prev]; push_cast; ring
          rw [hEq]; exact le_add_of_nonneg_right zero_le),
          hmNRC.trans hmCR, fun _ => hEngNoneR, fun eP h => by rw [hEngW] at h; cases h⟩
      | some eP =>
        have hTgtEP : G.target eP = i := by
          have hInc := hCredW.incoming i eP
          rw [← hCoreAt mW hmWLe i] at hInc; exact hInc hEngW
        have hSrcRev : G.source (G.reverse eP) = i := by rw [G.source_reverse, hTgtEP]
        have hBnd := (epoch_port_traffic_bounds run noStops start window init oldWithin posWidth (G.reverse eP)).2.2.1
        obtain ⟨mA, hmRA, hmALe, hTimeA, hResA⟩ :=
          epoch_ack_port_empty_by run noStops clock start window hmRLe (G.reverse eP) hBnd (ackCap (G.reverse eP))
        have hTimeABnd : time (first + mA) ≤ T_prev + ell + ((2 * width + 1 : Nat) : ℝ≥0) * ell := by
          have hSub : ((2 * width + 1 - epochAckSendsOn r first (G.reverse eP) mR : Nat) : ℝ≥0) ≤
              ((2 * width + 1 : Nat) : ℝ≥0) := by exact_mod_cast Nat.sub_le (2 * width + 1) _
          calc time (first + mA)
              ≤ time (first + mR) + ((2 * width + 1 - epochAckSendsOn r first (G.reverse eP) mR : Nat) : ℝ≥0) * ell := hTimeA
            _ ≤ time (first + mR) + ((2 * width + 1 : Nat) : ℝ≥0) * ell :=
                add_le_add le_rfl (mul_le_mul_of_nonneg_right hSub zero_le)
            _ ≤ T_prev + ell + ((2 * width + 1 : Nat) : ℝ≥0) * ell := add_le_add hTimeR le_rfl
        rcases hResA with rfl | hAck0
        · exact Or.inl (hTimeABnd.trans (by
            have hEq : T_nonrel + ((h' + 1 : Nat) : ℝ≥0) * (((2 * width + 2 : Nat) : ℝ≥0) * ell + wireD) =
                (T_prev + ell + ((2 * width + 1 : Nat) : ℝ≥0) * ell) + wireD := by dsimp only [T_prev]; push_cast; ring
            rw [hEq]; exact le_add_of_nonneg_right zero_le))
        · -- `engagedVia` stays `none` for all `k ≥ mR`, so `acks (rev eP)` stays `0` for all `k ≥ mA`!
          have hEngNoneAfter : ∀ k, mR ≤ k → k ≤ length → (node (r.stateAt (first + k)) i).core.engagedVia = none := by
            intro k hk1 hk2
            cases hE : (node (r.stateAt (first + k)) i).core.engagedVia with
            | none => rfl
            | some e0 =>
              exfalso
              have hLoop : ∀ t, mR ≤ t → t ≤ k →
                  (node (r.stateAt (first + t)) i).core.engagedVia = some e0 →
                  (node (r.stateAt (first + mR)) i).core.engagedVia = some e0 := by
                intro t ht1 htk
                induction t, ht1 using Nat.le_induction with
                | base => exact id
                | succ t' ht' iht =>
                  intro hE'
                  exact iht (by omega) ((after_work_drained_step run noStops start window init oldExact parentsOnlyOld hDrW
                    (hmWNR.trans (hmNRC.trans (hmCR.trans ht'))) (by omega)).1 i e0 hE')
              have hAtR := hLoop k hk1 le_rfl hE
              rw [hEngNoneR] at hAtR; cases hAtR
          have hAckStay0 : ∀ k, mA ≤ k → k ≤ length → (node (r.stateAt (first + k)) i).core.acks (G.reverse eP) = 0 := by
            intro k hk1 hk2
            induction k, hk1 using Nat.le_induction with
            | base => rw [hSrcRev] at hAck0; exact hAck0
            | succ k' hk' ih =>
              have hP := ih (Nat.le_of_succ_le hk2)
              have hNotE : (node (r.stateAt (first + k')) (G.source (G.reverse eP))).core.engagedVia ≠
                  some (G.reverse (G.reverse eP)) := by
                rw [hSrcRev, hEngNoneAfter k' (hmRA.trans hk') (Nat.le_of_succ_le hk2)]; simp
              have hLe := (after_work_drained_step run noStops start window init oldExact parentsOnlyOld hDrW
                (hmWNR.trans (hmNRC.trans (hmCR.trans (hmRA.trans hk')))) hk2).2 (G.reverse eP) hNotE
              rw [hSrcRev] at hLe; omega
          let isAckPkt : Packet → Bool := fun p => match p.payload with | .ack _ => true | _ => false
          have hNoNewAck : ∀ k, first + mA ≤ k → k < first + length → ∀ p u,
              r.events.get? k = some (.send (G.reverse eP) p, u) → isAckPkt p = false := by
            intro k h1 h2 p u hEvK
            cases hP : p.payload with
            | work _ | finish => simp [isAckPkt, hP]
            | ack fl =>
              exfalso
              have hLoc := actor_step (run.2 k (.send (G.reverse eP) p) u hEvK)
              change localStep G root width (G.source (G.reverse eP))
                (node (r.stateAt k) (G.source (G.reverse eP)))
                (.send (G.reverse eP) p) (node u (G.source (G.reverse eP))) at hLoc
              cases p with | mk ep pay =>
              simp only at hP; subst hP; rw [hSrcRev] at hLoc
              rcases hLoc with ⟨_, _, _, _, next, hIn, _⟩
              rcases hIn with ⟨_, _, hPos, _⟩
              have hZ := hAckStay0 (k - first) (by omega) (by omega)
              rw [show first + (k - first) = k by omega] at hZ; omega
          have hD := wire_filter_drained_by clock flush hmALe (G.reverse eP) isAckPkt hNoNewAck
          have hTNext : T_prev + ell + ((2 * width + 1 : Nat) : ℝ≥0) * ell + wireD =
              T_nonrel + ((h' + 1 : Nat) : ℝ≥0) * (((2 * width + 2 : Nat) : ℝ≥0) * ell + wireD) := by
            dsimp only [T_prev]; push_cast; ring
          refine byCutoff_imp (fun m hm hM => ?_)
            (byCutoff_mono_time (by rw [← hTNext]; exact add_le_add hTimeABnd le_rfl) hD)
          refine ⟨hmNRC.trans (hmCR.trans (hmRA.trans hM.1)), fun _ => hEngNoneAfter m (hmRA.trans hM.1) hm,
            fun eP' hEq' _ => ?_⟩
          rw [hEngW] at hEq'; cases Option.some.inj hEq'
          refine ⟨hAckStay0 m hM.1 hm, fun p hp fl hEq => ?_⟩
          have hF := hM.2 p hp; simp [isAckPkt, hEq] at hF
  -- Now ALL non-root nodes `i` have `rank i < Fintype.card Node`, so all children of `root` are cleared by
  -- `T_all := T_nonrel + (Fintype.card Node : ℝ≥0) * (((2 * width + 2 : Nat) : ℝ≥0) * ell + wireD)`!
  let T_all : ℝ≥0 := T_nonrel + (Fintype.card Node : ℝ≥0) * (((2 * width + 2 : Nat) : ℝ≥0) * ell + wireD)
  have hBaseAll : time first ≤ T_all := hBaseNonrel.trans (le_add_of_nonneg_right (by positivity))
  have hAllNonRoot := byCutoff_forall_pred_monotone hBaseAll
    (fun i : Node => i ≠ root) NodeCleared
    (fun i _ m1 m2 h12 h2 h => hNodeClearedMono i m1 m2 h12 h2 h)
    (fun i hNeR => hRankCleared (Fintype.card Node) i hNeR (hRankLt i))
  rcases hAllNonRoot with hEnd | ⟨mAll0, hmAll0Le, hTimeAll0, hAll0⟩
  · change time (first + length) ≤ T_goal
    rw [← hT_nonrel_le]; exact hEnd.trans (le_add_of_nonneg_right zero_le)
  let mAll := max mNR mAll0
  have hmNRAll : mNR ≤ mAll := le_max_left _ _
  have hmAll0All : mAll0 ≤ mAll := le_max_right _ _
  have hmAllLe : mAll ≤ length := max_le hmNRLe hmAll0Le
  have hTimeAll : time (first + mAll) ≤ T_all := by
    rcases le_total mNR mAll0 with h | h
    · rw [show mAll = mAll0 from max_eq_right h]; exact hTimeAll0
    · rw [show mAll = mNR from max_eq_left h]
      exact hTimeNR.trans (le_add_of_nonneg_right (by positivity))
  by_cases hEqLen : mAll = length
  · change time (first + length) ≤ T_goal
    rw [← hEqLen, ← hT_nonrel_le]; exact hTimeAll.trans (le_add_of_nonneg_right zero_le)
  -- At `mAll < length`, root is `ready`, `started = true`, and `reported = false`!
  -- So root's `.close` task is enabled and fires within `+ ell`!
  obtain ⟨bDur, hbEq, hbLe⟩ := closeCap
  let localTask : Task G root := .inr (.inr (.inr (.inl .close)))
  let cClose : (tasks G root width).Task := ⟨.inl root, localTask⟩
  have mkCloseEn : ∀ m, mAll ≤ m → m < length →
      (tasks G root width).Enabled cClose (r.stateAt (first + m)) := by
    intro m hm1 hmLt
    have hmLe : m ≤ length := Nat.le_of_lt hmLt
    have hInM := actual_phase_interval run noStops start window m hmLe
    have hReadyR := hReadyOfChildren m (hmNRAll.trans hm1) hmLe root (fun c hHC => by
      have hCNeR : c ≠ root := by
        intro hR; subst c; exact (WellFounded.transGen hCredW.acyclic).irrefl.irrefl root (.single hHC)
      exact hNodeClearedMono c mAll0 m (hmAll0All.trans hm1) hmLe (hAll0 c hCNeR))
    have hRootOld : old root = some 0 := (oldExact root 0).mpr ⟨Nat.zero_le _, HopWalk.zero, fun _ h => (Nat.not_lt_zero _ h).elim⟩
    have hDrM := allWorkDrained_mono run noStops start window init oldExact parentsOnlyOld
      (hmWNR.trans (hmNRAll.trans hm1)) hmLe hDrW
    have hStR := (hDrM.1.1 root 0 hRootOld).2
    have hNotRep := hNotReported m hmLt
    let s := r.stateAt (first + m)
    let family := PointToPoint.localTasks (endpoints G root width) (processTasks G root width)
    let nextCore : Integrated.LocalState Edge := {(node s root).core with reported := true}
    exact (family_task_enabled_iff (PointToPoint.compatible (endpoints G root width)) family
      s (.inl root) localTask).mpr
      ⟨.internal root .close, {node s root with core := nextCore},
        by simp [family, PointToPoint.localTasks, processTasks, taskOf, localTask],
        ⟨rfl, hInM.unfinished root, nextCore, ⟨rfl, rfl, hInM.running root, hStR, hReadyR, hNotRep, rfl⟩, rfl⟩⟩
  obtain ⟨j, hge, ⟨act, u, hEvJ, hOr⟩, hTimeJ⟩ :=
    clock.wait cClose (first + mAll) bDur hbEq (mkCloseEn mAll le_rfl (lt_of_le_of_ne hmAllLe hEqLen))
  have hTimeGoal : time (j + 1) ≤ T_goal := by
    rw [← hT_nonrel_le]
    exact (hTimeJ.trans (add_le_add le_rfl hbLe)).trans (add_le_add hTimeAll le_rfl)
  by_cases hOut : first + length ≤ j + 1
  · exact (clock.mono hOut).trans hTimeGoal
  · push Not at hOut
    rcases hOr with hMem | hDis
    · change taskOf G root act = some localTask at hMem
      cases act with
      | internal i cmd =>
        by_cases hi : i = root
        · subst i
          cases cmd with
          | close =>
            have hLoc := actor_step (run.2 j (.internal root .close) u hEvJ)
            change localStep G root width root (node (r.stateAt j) root) (.internal root .close) (node u root) at hLoc
            rcases hLoc with ⟨_, _, nextCore, ⟨_, _, _, _, _, _, hNC⟩, hEqU⟩
            have hPost : r.stateAt (j + 1) = u := by simp [Path.stateAt, hEvJ]
            have hNR1 := hNotReported (j + 1 - first) (by omega)
            rw [show first + (j + 1 - first) = j + 1 by omega, hPost, hEqU, hNC] at hNR1
            cases hNR1
          | block _ | advance | finish => simp [taskOf, localTask] at hMem
        · simp [taskOf, hi, localTask] at hMem
      | send e' p' =>
        rcases p' with ⟨_, pay'⟩
        cases pay' <;> (unfold taskOf at hMem; simp [localTask] at hMem)
      | receive _ _ | respond _ _ | stop _ => unfold taskOf at hMem; simp [localTask] at hMem
      | invoke _ x => exact x.elim
    · rw [← Path.poststate hEvJ] at hDis
      exfalso
      have hEn1 := mkCloseEn (j + 1 - first) (by omega) (by omega)
      rw [show first + (j + 1 - first) = j + 1 by omega] at hEn1
      exact hDis hEn1

/-- Post-close decision deadline: from a `ClosedCut` at `n` (poststate of root `.close`),
the very next event at `n` (`.advance` or `.finish`) finishes by `time n + ell`. -/
private lemma closed_cut_decision_time {n : Nat} {ell : ℝ≥0}
    (run : r.IsExecution (network G root width)) (noStops : NoStops r)
    (clock : r.Admissible (tasks G root width) bound time)
    (cut : ClosedCut G root (r.stateAt n))
    (running : (node (r.stateAt n) root).core.stopped = false)
    (advCap : ∃ b, bound ⟨.inl root, .inr (.inr (.inr (.inl .advance)))⟩ = some b ∧ b.val ≤ ell)
    (finCap : ∃ b, bound ⟨.inl root, .inr (.inr (.inr (.inl .finish)))⟩ = some b ∧ b.val ≤ ell) :
    (∃ u, (r.events.get? n = some (.internal root .advance, u) ∨
      r.events.get? n = some (.internal root .finish, u))) ∧
    time (n + 1) ≤ time n + ell := by
  let s := r.stateAt n
  let family := PointToPoint.localTasks (endpoints G root width) (processTasks G root width)
  by_cases hFound : (node s root).found = true
  · obtain ⟨bDur, hbEq, hbLe⟩ := advCap
    let localTask : Task G root := .inr (.inr (.inr (.inl .advance)))
    let c : (tasks G root width).Task := ⟨.inl root, localTask⟩
    have hEn : (tasks G root width).Enabled c s :=
      (family_task_enabled_iff (PointToPoint.compatible (endpoints G root width)) family
        s (.inl root) localTask).mpr
        ⟨.internal root .advance, reset ((node s root).epoch + 1) (node s root),
          by simp [family, PointToPoint.localTasks, processTasks, taskOf, localTask],
          ⟨rfl, rfl, running, cut.unfinished root, cut.reported, hFound, cut.drained root, rfl⟩⟩
    obtain ⟨j, hge, ⟨act, u, hEvJ, _⟩, hTimeJ⟩ := clock.wait c n bDur hbEq hEn
    have hPresent : (r.events.get? n).isSome := by
      cases hEvN : r.events.get? n with
      | some _ => rfl
      | none =>
        -- If `r.events.get? n = none`, then by `Path` prefix-closedness, `r.events.get? j = none` for all `j ≥ n`!
        -- Wait: `r.events` is a `Word`, where `get? n = none → get? j = none`!
        exact absurd hEvJ (by rw [r.events.none_of_le hEvN hge]; simp)
    obtain ⟨⟨aN, uN⟩, hEvN⟩ := Option.isSome_iff_exists.mp hPresent
    have hDec := closed_barrier_next_event cut (run.2 _ _ _ hEvN) (fun j same => noStops _ j _ (same ▸ hEvN))
    exact ⟨⟨uN, by rcases hDec with rfl | rfl; exact Or.inl hEvN; exact Or.inr hEvN⟩,
      (clock.mono (Nat.succ_le_succ hge)).trans (hTimeJ.trans (add_le_add le_rfl hbLe))⟩
  · have hFoundF : (node s root).found = false := Bool.eq_false_iff.mpr hFound
    obtain ⟨bDur, hbEq, hbLe⟩ := finCap
    let localTask : Task G root := .inr (.inr (.inr (.inl .finish)))
    let c : (tasks G root width).Task := ⟨.inl root, localTask⟩
    have hEn : (tasks G root width).Enabled c s :=
      (family_task_enabled_iff (PointToPoint.compatible (endpoints G root width)) family
        s (.inl root) localTask).mpr
        ⟨.internal root .finish, finishHere (node s root),
          by simp [family, PointToPoint.localTasks, processTasks, taskOf, localTask],
          ⟨rfl, rfl, running, cut.unfinished root, cut.reported, hFoundF, cut.drained root, rfl⟩⟩
    obtain ⟨j, hge, ⟨act, u, hEvJ, _⟩, hTimeJ⟩ := clock.wait c n bDur hbEq hEn
    have hPresent : (r.events.get? n).isSome := by
      cases hEvN : r.events.get? n with
      | some _ => rfl
      | none => exact absurd hEvJ (by rw [r.events.none_of_le hEvN hge]; simp)
    obtain ⟨⟨aN, uN⟩, hEvN⟩ := Option.isSome_iff_exists.mp hPresent
    have hDec := closed_barrier_next_event cut (run.2 _ _ _ hEvN) (fun j same => noStops _ j _ (same ▸ hEvN))
    exact ⟨⟨uN, by rcases hDec with rfl | rfl; exact Or.inl hEvN; exact Or.inr hEvN⟩,
      (clock.mono (Nat.succ_le_succ hge)).trans (hTimeJ.trans (add_le_add le_rfl hbLe))⟩

/-- Bundled local-task time caps (`≤ ell`) for all process tasks in Hybrid BFS `Epochs`. -/
structure LocalTaskCaps (G : Wiring Node Edge) (root : Node) (width : Nat)
    (bound : (tasks G root width).Task → Option Duration) (ell : ℝ≥0) : Prop where
  workCap : ∀ e : Edge, ∃ b, bound ⟨.inl (G.source e), .inl ⟨e, rfl⟩⟩ = some b ∧ b.val ≤ ell
  ackCap : ∀ e : Edge, ∃ b, bound ⟨.inl (G.source e), .inr (.inl ⟨e, rfl⟩)⟩ = some b ∧ b.val ≤ ell
  finishCap : ∀ e : Edge, ∃ b, bound ⟨.inl (G.source e), .inr (.inr (.inl ⟨e, rfl⟩))⟩ = some b ∧ b.val ≤ ell
  beginCap : ∃ b, bound ⟨.inl root, .inr (.inr (.inr (.inl (.block .begin))))⟩ = some b ∧ b.val ≤ ell
  releaseCap : ∀ i : Node, ∃ b, bound ⟨.inl i, .inr (.inr (.inr (.inl (.block .release))))⟩ = some b ∧ b.val ≤ ell
  closeCap : ∃ b, bound ⟨.inl root, .inr (.inr (.inr (.inl .close)))⟩ = some b ∧ b.val ≤ ell
  advanceCap : ∃ b, bound ⟨.inl root, .inr (.inr (.inr (.inl .advance)))⟩ = some b ∧ b.val ≤ ell
  finishCmdCap : ∃ b, bound ⟨.inl root, .inr (.inr (.inr (.inl .finish)))⟩ = some b ∧ b.val ≤ ell
  respondCap : ∀ i : Node, ∃ b, bound ⟨.inl i, .inr (.inr (.inr (.inr ())))⟩ = some b ∧ b.val ≤ ell

/-- Single-epoch parallel outcome theorem: from any `PhaseSeed` with `parentsOnlyOld`,
either the execution reaches `finishedAt r G root n` with `time (n + 1) ≤ time first + epochParallelBound H_old width N ell wireD`,
or it advances to `PhaseSeed` for `epoch + 1` (preserving `parentsOnlyOld`) at `next > first` with
`time next ≤ time first + epochParallelBound H_old width N ell wireD` and strict growth beyond `(blockAt width epoch).base`.
Also records `(transit (r.stateAt m) e).length ≤ 4 * width + 2` for every `m` in the epoch! -/
theorem epoch_parallel_phase_time_bound {first H_old : Nat} {ell wireD : ℝ≥0}
    (fair : r.IsFairExecution (tasks G root width)) (noStops : NoStops r)
    (clock : r.Admissible (tasks G root width) bound time)
    (caps : LocalTaskCaps G root width bound ell)
    (wire : WireDeliveryCap r time wireD)
    (flush : WireFlushCap r time wireD)
    (posWidth : 0 < width)
    (seed : PhaseSeed G root width r first epoch old parents)
    (parentsOnlyOld : ∀ i, old i = none → parents i = none)
    (oldBounded : ∀ i d, old i = some d → d ≤ H_old) :
    (∃ n ≥ first, finishedAt r G root n ∧
      (∀ m, first ≤ m → m ≤ n + 1 → ∀ e, (transit (r.stateAt m) e).length ≤ 4 * width + 2) ∧
      time (n + 1) ≤ time first + epochParallelBound H_old width (Fintype.card Node) ell wireD) ∨
    (∃ next > first, ∃ nextDepths nextParents,
      PhaseSeed G root width r next (epoch + 1) nextDepths nextParents ∧
      (∀ i, nextDepths i = none → nextParents i = none) ∧
      (∃ i d, (blockAt width epoch).base < d ∧ i ∈ frontier G root d) ∧
      (∀ m, first ≤ m → m ≤ next → ∀ e, (transit (r.stateAt m) e).length ≤ 4 * width + 2) ∧
      time next ≤ time first + epochParallelBound H_old width (Fintype.card Node) ell wireD) := by
  classical
  have run := fair.1
  have oldWithin : ∀ i d, old i = some d → d ≤ (blockAt width epoch).base :=
    fun i d h => ((seed.exactDepths i d).mp h).1
  obtain ⟨nClose, hge, tClose, hEvClose⟩ :=
    fair_actual_epoch_closes fair noStops seed.valid seed.init oldWithin
  have hExK : ∃ k, ∃ t, r.events.get? (first + k) = some (.internal root .close, t) :=
    ⟨nClose - first, tClose, by rw [show first + (nClose - first) = nClose by omega]; exact hEvClose⟩
  let k := Nat.find hExK
  obtain ⟨tK, hEvK⟩ := Nat.find_spec hExK
  have hFirstClose : ∀ j < k, ∀ s, r.events.get? (first + j) ≠ some (.internal root .close, s) :=
    fun j hj s h => Nat.find_min hExK hj ⟨s, h⟩
  have hWin : PhaseWindow r root epoch first (k + 1) :=
    window_to_first_close run seed hEvK hFirstClose
  -- Before `first + k`, root has `reported = false`!
  have hNotRep : ∀ m < k + 1, (node (r.stateAt (first + m)) root).core.reported = false := by
    intro m hm
    induction m with
    | zero =>
      have hInitR := seed.init (.inl root)
      have hEpR := (hWin.active 0 (Nat.zero_le _)).1
      simp only [Nat.add_zero] at hEpR ⊢
      have hEq : (node (r.stateAt first) root).core = Integrated.makeInitial G old parents root := by
        simpa [Integrated.node, blockConfig, phaseView, hEpR,
          PointToPoint.family, Integrated.endpoints, Integrated.process] using hInitR
      rw [hEq]; rfl
    | succ m' ihm =>
      have hPrev := ihm (Nat.lt_of_succ_lt hm)
      cases hEv : r.events.get? (first + m') with
      | none =>
        have hSt : r.stateAt (first + (m' + 1)) = r.stateAt (first + m') := by
          simp [Path.stateAt, hEv]
        rw [hSt]; exact hPrev
      | some ev =>
        rcases ev with ⟨a, u⟩
        have hPost : r.stateAt (first + (m' + 1)) = u := by
          simp [Path.stateAt, hEv]
        have hStep := run.2 _ _ _ hEv
        rw [hPost]
        by_cases hAct : actor G a = root
        · have hLoc := hAct ▸ actor_step hStep
          cases a with
          | invoke _ x => exact x.elim
          | stop _ => rcases hLoc with ⟨_, hEq⟩; rw [hEq]; exact hPrev
          | respond _ _ => rcases hLoc with ⟨_, _, _, _, _, hEq⟩; rw [hEq]; exact hPrev
          | internal _ c =>
            cases c with
            | advance =>
              rcases hLoc with ⟨_, _, _, _, _, _, _, hEq⟩; rw [hEq]; rfl
            | finish =>
              rcases hLoc with ⟨_, _, _, _, _, _, _, hEq⟩; rw [hEq]; exact hPrev
            | close =>
              rcases hLoc with ⟨hIsR, _⟩
              exact (hFirstClose m' (by omega) u (by rw [← hIsR]; exact hEv)).elim
            | block cmd =>
              rcases hLoc with ⟨_, _, next, hIn, hEq⟩
              cases cmd with
              | begin => rcases hIn with ⟨_, _, _, _, hN⟩; rw [hEq, hN]; unfold Integrated.activate; split_ifs <;> exact hPrev
              | release => rcases hIn with ⟨_, hNe, _⟩; exact (hNe rfl).elim
          | send _ p =>
            rcases p with ⟨ep, pay⟩
            cases pay with
            | finish => rcases hLoc with ⟨_, _, _, _, _, hEq⟩; rw [hEq]; exact hPrev
            | ack _ => rcases hLoc with ⟨_, _, _, _, next, hIn, hEq⟩; rcases hIn with ⟨_, _, _, hN⟩; rw [hEq, hN]; exact hPrev
            | work job =>
              rcases hLoc with ⟨_, _, _, next, hIn, hEq⟩
              cases job with
              | wake _ => rcases hIn with ⟨_, _, _, _, _, hN⟩; rw [hEq, hN]; exact hPrev
              | search _ => rcases hIn with ⟨_, _, _, _, _, hN⟩; rw [hEq, hN]; exact hPrev
              | register _ => rcases hIn with ⟨_, _, _, _, _, hN⟩; rw [hEq, hN]; exact hPrev
          | receive e' p =>
            rcases hLoc with ⟨_, hEq⟩; rw [hEq]; unfold receivePacket
            by_cases hDis : ((node (r.stateAt (first + m')) root).core.stopped ||
                (node (r.stateAt (first + m')) root).finished) = true
            · simp only [hDis, ↓reduceIte]; exact hPrev
            · have hDisF : ((node (r.stateAt (first + m')) root).core.stopped ||
                  (node (r.stateAt (first + m')) root).finished) = false := Bool.eq_false_iff.mpr hDis
              simp only [hDisF, Bool.false_eq_true, ↓reduceIte]
              rcases p with ⟨ep, pay⟩
              cases pay with
              | finish => split_ifs <;> simp only [finishHere, hPrev]
              | ack _ => split_ifs <;> exact hPrev
              | work job =>
                by_cases hSame : ep = (node (r.stateAt (first + m')) root).epoch
                · simp only [hSame, ↓reduceIte]
                  unfold acceptWork Integrated.receiveWork; split_ifs
                  · exact hPrev
                  · have hER : ∀ st : Integrated.LocalState Edge,
                        (Integrated.engageOrAck G root root e' st).reported = st.reported := by
                      intro st; unfold Integrated.engageOrAck; split_ifs <;> rfl
                    cases job with
                    | register _ => simp [Integrated.perform, hER, hPrev]
                    | search _ => simp [Integrated.perform, hER, hPrev]
                    | wake _ => simp only [Integrated.perform]; split_ifs <;> (try unfold Integrated.activate; try split_ifs) <;> simp [hER, hPrev]
                · simp only [hSame, ↓reduceIte, ne_eq, not_true_eq_false, false_and, and_false]
                  exact hPrev
        · rw [other_endpoint hStep hAct]; exact hPrev
  have hCloseTime := epoch_parallel_phase_close_bound run noStops clock seed.valid hWin seed.init
    seed.exactDepths seed.correctParents parentsOnlyOld oldBounded posWidth wire flush
    caps.workCap caps.ackCap caps.beginCap caps.releaseCap caps.closeCap hNotRep
  have hPostClose : r.stateAt (first + (k + 1)) = tK := Path.poststate hEvK
  have hCut : ClosedCut G root (r.stateAt (first + (k + 1))) :=
    hPostClose.symm ▸ actual_close_barrier run noStops seed.valid hWin seed.init seed.exactDepths seed.correctParents hEvK
  have hRunClose := (actual_phase_interval run noStops seed.valid hWin (k + 1) le_rfl).running root
  obtain ⟨⟨uDec, hDec⟩, hDecTime⟩ := closed_cut_decision_time run noStops clock hCut hRunClose
    caps.advanceCap caps.finishCmdCap
  have hTotalTime : time (first + (k + 1) + 1) ≤
      time first + epochParallelBound H_old width (Fintype.card Node) ell wireD := by
    calc time (first + (k + 1) + 1) ≤ time (first + (k + 1)) + ell := hDecTime
      _ ≤ (time first + ((ell + (H_old : ℝ≥0) * (ell + wireD)) +
            (width : ℝ≥0) * (((2 * width + 1 : Nat) : ℝ≥0) * ell + wireD) +
            (((2 * width + 1 : Nat) : ℝ≥0) * ell + wireD) +
            (((2 * width + 1 : Nat) : ℝ≥0) * ell + wireD) +
            (Fintype.card Node : ℝ≥0) * (((2 * width + 2 : Nat) : ℝ≥0) * ell + wireD) +
            ell)) + ell := add_le_add hCloseTime le_rfl
      _ = time first + epochParallelBound H_old width (Fintype.card Node) ell wireD := by
          unfold epochParallelBound; ring
  -- Per-epoch transit length bound for all `m ∈ [first, first + k + 2]`:
  have hTrEpoch : ∀ m, first ≤ m → m ≤ first + (k + 1) + 1 → ∀ e,
      (transit (r.stateAt m) e).length ≤ 4 * width + 2 := by
    intro m hm1 hm2 e
    by_cases hEnd : m = first + (k + 1) + 1
    · subst hEnd
      have hPostD : r.stateAt (first + (k + 1) + 1) = uDec := by
        rcases hDec with hA | hF
        · simp [Path.stateAt, hA]
        · simp [Path.stateAt, hF]
      have hEqTr : transit uDec e = transit (r.stateAt (first + (k + 1))) e := by
        rcases hDec with hA | hF
        · exact fifo_other_action' (e := e) (run.2 _ _ _ hA) (fun _ => ⟨by simp, by simp⟩)
        · exact fifo_other_action' (e := e) (run.2 _ _ _ hF) (fun _ => ⟨by simp, by simp⟩)
      rw [hPostD, hEqTr, hCut.empty e]; simp
    · have hBnd := (epoch_port_traffic_bounds run noStops seed.valid hWin seed.init oldWithin posWidth e).2.2.2
        (m - first) (by omega)
      rw [show first + (m - first) = m by omega] at hBnd; exact hBnd
  rcases hDec with hAdv | hFin
  · -- Advance branch:
    have hNext := actual_close_then_advance run noStops seed.valid hWin seed.init
      seed.exactDepths seed.correctParents hEvK hAdv
    have hPostAdv : r.stateAt (first + (k + 1) + 1) = uDec := by simp [Path.stateAt, hAdv]
    have hDisc := actual_advance_discovery_empty run hAdv hCut.empty
    rw [(actual_phase_interval run noStops seed.valid hWin (k + 1) le_rfl).rootEpoch] at hDisc
    have hGrowth : ∃ i d, (blockAt width epoch).base < d ∧ i ∈ frontier G root d := by
      have hFlag := actual_close_flag_iff_growth run noStops seed.valid hWin seed.init seed.initialBits
        seed.exactDepths seed.correctParents hEvK
      have hFoundT : (node tK root).found = true := by
        have hLoc := actor_step (run.2 _ _ _ hAdv)
        rw [← hPostClose]; exact hLoc.2.2.2.2.2.1
      obtain ⟨i, d, hGt, _, hFr⟩ := hFlag.mp hFoundT
      exact ⟨i, d, hGt, hFr⟩
    -- Prove `parentsOnlyOld` for `nextDepths`, `nextParents` via `integrated_distance_sound`!
    have hParOnlyNext : ∀ i, (node (r.stateAt (first + k)) i).core.search.work.distance = none →
        (node (r.stateAt (first + k)) i).core.search.work.parent = none := by
      obtain ⟨path, pathRun, _, pathStates, _⟩ := actual_phase_execution run noStops seed.valid hWin seed.init
      have hSndK := (integrated_distance_sound pathRun seed.exactDepths parentsOnlyOld k).2.1
      intro i hNone
      have hInK := actual_phase_interval run noStops seed.valid hWin k (Nat.le_succ k)
      by_cases hEpI : (node (r.stateAt (first + k)) i).epoch = epoch
      · have hP := hSndK i
        rw [pathStates k (Nat.le_succ k)] at hP
        simp only [Integrated.node, blockConfig, phaseView, hEpI, lt_irrefl, ↓reduceIte] at hP
        exact hP hNone
      · have hLt : (node (r.stateAt (first + k)) i).epoch < epoch :=
          lt_of_le_of_ne (hInK.epochBound i) hEpI
        have hP := hSndK i
        rw [pathStates k (Nat.le_succ k)] at hP
        simp only [Integrated.node, blockConfig, phaseView, hLt, ↓reduceIte, reset] at hP
        exact hP hNone
    refine Or.inr ⟨first + (k + 1) + 1, by omega,
      fun i => (node (r.stateAt (first + k)) i).core.search.work.distance,
      fun i => (node (r.stateAt (first + k)) i).core.search.work.parent,
      ⟨hPostAdv.symm ▸ hNext.1, hPostAdv.symm ▸ hNext.2.1, hPostAdv.symm ▸ hDisc,
        hNext.2.2.1, hNext.2.2.2⟩,
      hParOnlyNext, hGrowth, hTrEpoch, hTotalTime⟩
  · -- Finish branch:
    have hSnap := actual_close_snapshot run noStops seed.valid hWin seed.init
      seed.exactDepths seed.correctParents hEvK
    have hCov := actual_close_then_finish_covers run noStops seed.valid hWin seed.init
      seed.initialBits seed.exactDepths seed.correctParents posWidth hEvK hFin
    have hFinAt : finishedAt r G root (first + (k + 1)) := by
      have hStab := actual_phase_interval run noStops seed.valid hWin (k + 1) le_rfl
      have hBefore := actual_phase_interval run noStops seed.valid hWin k (Nat.le_succ _)
      have hCloseMove := run.2 _ _ _ hEvK
      have hRootUpd := (close_local_update hCloseMove).2
      have hLocEq : ∀ i,
          (node (r.stateAt (first + (k + 1))) i).core.search.work.distance =
            (node (r.stateAt (first + k)) i).core.search.work.distance ∧
          (node (r.stateAt (first + (k + 1))) i).core.search.work.parent =
            (node (r.stateAt (first + k)) i).core.search.work.parent ∧
          (node (r.stateAt (first + (k + 1))) i).core.children =
            (node (r.stateAt (first + k)) i).core.children ∧
          (node (r.stateAt (first + (k + 1))) i).epoch =
            (node (r.stateAt (first + k)) i).epoch := by
        intro i; rw [hPostClose]
        by_cases hi : root = i
        · subst hi; rw [hRootUpd]; exact ⟨rfl, rfl, rfl, rfl⟩
        · rw [other_endpoint hCloseMove (show actor G (.internal root .close : Act Node Edge) ≠ i from hi)]
          exact ⟨rfl, rfl, rfl, rfl⟩
      refine ⟨⟨uDec, hFin⟩, ⟨fun i d => ?_, fun i d hD => ?_, fun e => ?_⟩, hCut, hStab.running, ?_⟩
      · rw [(hLocEq i).1]
        constructor
        · intro h; exact ((hSnap.1 i d).mp h).2
        · intro hFr
          obtain ⟨d', hd'Le, hW'⟩ := hCov i d hFr.1
          have hEqD : d ≤ d' := by by_contra hGt; push Not at hGt; exact hFr.2 d' hGt hW'
          exact (hSnap.1 i d).mpr ⟨hEqD.trans (hd'Le.trans (Nat.le_add_right _ _)), hFr⟩
      · change (node (r.stateAt (first + (k + 1))) i).core.search.work.distance = some (d + 1) at hD
        rw [(hLocEq i).1] at hD
        obtain ⟨e, hPar, hTgt, hSrcD⟩ := hSnap.2.1 i d hD
        exact ⟨e, by simpa only [(hLocEq i).2.1] using hPar, hTgt, by simpa only [(hLocEq (G.source e)).1] using hSrcD⟩
      · rw [(hLocEq (G.source e)).2.2.1, (hLocEq (G.target e)).2.1]
        exact hSnap.2.2.1 e
      · intro i d hD
        rw [hStab.rootEpoch, (hLocEq i).2.2.2]
        have hPrevD : (node (r.stateAt (first + k)) i).core.search.work.distance = some d := by
          rw [← (hLocEq i).1]; exact hD
        obtain ⟨hIn, hLayer⟩ := (hSnap.1 i d).mp hPrevD
        have hBit : (node tK root).found = false := by
          have hLoc := actor_step (run.2 _ _ _ hFin)
          rw [← hPostClose]; exact hLoc.2.2.2.2.2.1
        have hGrowth := actual_close_flag_iff_growth run noStops seed.valid hWin seed.init seed.initialBits
          seed.exactDepths seed.correctParents hEvK
        have hOldB : d ≤ (blockAt width epoch).base := by
          by_contra! hBey
          have hY := hGrowth.mpr ⟨i, d, hBey, hIn, hLayer⟩
          rw [hBit] at hY; cases hY
        have hKnownOld := (seed.exactDepths i d).mpr ⟨hOldB, hLayer⟩
        have hReach := Integrated.recorded_old_vertex_in_tree
          (fun j d0 h0 => ((seed.exactDepths j d0).mp h0).2) seed.correctParents hKnownOld
        obtain ⟨path0, legal0, nonstop0, matching0, report0⟩ :=
          actual_close_projects_to_report run noStops seed.valid hWin seed.init hEvK
        have hSt := Integrated.report_old_tree_started legal0 nonstop0 report0 hReach
        rw [matching0] at hSt
        change (phaseView epoch (node (r.stateAt (first + k)) i)).core.search.started = true at hSt
        by_contra hDiff
        have hOlder : (node (r.stateAt (first + k)) i).epoch < epoch := lt_of_le_of_ne (hBefore.epochBound i) hDiff
        simp [phaseView, hOlder, reset] at hSt
    exact Or.inl ⟨first + (k + 1), by omega, hFinAt, hTrEpoch, hTotalTime⟩

end ParallelEpochPhases

section GlobalParallelTime

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable [Fintype Node] [Fintype Edge]
variable {G : Wiring Node Edge} {root : Node} {width : Nat}
variable {r : Path (Config Node Edge) (Act Node Edge)}
variable {bound : (tasks G root width).Task → Option Duration}
variable {time : Nat → ℝ≥0}

/-- Multi-epoch parallel finish bound: from `initial_phase_seed` at step `0`,
root executes `.internal root .finish` at some `finishIdx` within
`R * epochParallelBound H width N ell wireD`, where `R = (H + width - 1) / width + 1`
(completely independent of `|E|`!). Also establishes the pre-finish transit occupancy
bound `(transit (r.stateAt m) e).length ≤ 4 * width + 2` for all `m ≤ finishIdx + 1`. -/
theorem fair_hybrid_bfs_parallel_finish_bound {H : Nat} {ell wireD : ℝ≥0}
    (fair : r.IsFairExecution (tasks G root width)) (noStops : NoStops r)
    (clock : r.Admissible (tasks G root width) bound time)
    (caps : LocalTaskCaps G root width bound ell)
    (wire : WireDeliveryCap r time wireD)
    (flush : WireFlushCap r time wireD)
    (posWidth : 0 < width)
    (reachableWithin : ∀ i d, i ∈ frontier G root d → d ≤ H) :
    ∃ finishIdx, finishedAt r G root finishIdx ∧
      (∀ m ≤ finishIdx + 1, ∀ e, (transit (r.stateAt m) e).length ≤ 4 * width + 2) ∧
      time (finishIdx + 1) ≤ time 0 +
        (((H + width - 1) / width + 1 : Nat) : ℝ≥0) *
          epochParallelBound H width (Fintype.card Node) ell wireD := by
  let R := (H + width - 1) / width
  have hChain : ∀ rem (first epoch : Nat) (old : Node → Option Nat) (parents : Node → Option Edge),
      R - epoch ≤ rem →
      PhaseSeed G root width r first epoch old parents →
      (∀ i, old i = none → parents i = none) →
      (∀ m ≤ first, ∀ e, (transit (r.stateAt m) e).length ≤ 4 * width + 2) →
      ∃ finishIdx ≥ first, finishedAt r G root finishIdx ∧
        (∀ m ≤ finishIdx + 1, ∀ e, (transit (r.stateAt m) e).length ≤ 4 * width + 2) ∧
        time (finishIdx + 1) ≤ time first +
          ((rem + 1 : Nat) : ℝ≥0) * epochParallelBound H width (Fintype.card Node) ell wireD := by
    intro rem
    induction rem with
    | zero =>
      intro first epoch old parents hRem0 seed hParOnly hPreTr
      have hOldBnd : ∀ i d, old i = some d → d ≤ H :=
        fun i d h => reachableWithin i d ((seed.exactDepths i d).mp h).2
      rcases epoch_parallel_phase_time_bound fair noStops clock caps wire flush posWidth seed hParOnly hOldBnd with
        ⟨n, hge, hFin, hTrEp, hTimeN⟩ | ⟨next, _, _, _, _, _, ⟨i, d, hGt, hFr⟩, _, _⟩
      · refine ⟨n, hge, hFin, fun m hm e => ?_, by simpa using hTimeN⟩
        by_cases hLeF : m ≤ first
        · exact hPreTr m hLeF e
        · exact hTrEp m (by omega) hm e
      · -- Contradiction: `epoch * width < d ≤ H`, so `epoch < R`, contradicting `R - epoch ≤ 0`!
        exfalso
        have hdLeH : d ≤ H := reachableWithin i d hFr
        have hLtH : epoch * width < H := lt_of_lt_of_le hGt hdLeH
        have hLtR : epoch < R := by
          dsimp only [R]
          have h1 : (epoch + 1) * width ≤ H + width - 1 := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          have h2 : epoch + 1 ≤ (H + width - 1) / width :=
            (Nat.le_div_iff_mul_le posWidth).mpr h1
          omega
        omega
    | succ rem' ih =>
      intro first epoch old parents hRem seed hParOnly hPreTr
      have hOldBnd : ∀ i d, old i = some d → d ≤ H :=
        fun i d h => reachableWithin i d ((seed.exactDepths i d).mp h).2
      rcases epoch_parallel_phase_time_bound fair noStops clock caps wire flush posWidth seed hParOnly hOldBnd with
        ⟨n, hge, hFin, hTrEp, hTimeN⟩ | ⟨next, hGtF, nextDepths, nextParents, nextSeed, nextParOnly, ⟨i, d, hGt, hFr⟩, hTrEp, hTimeNext⟩
      · refine ⟨n, hge, hFin, fun m hm e => ?_, ?_⟩
        · by_cases hLeF : m ≤ first
          · exact hPreTr m hLeF e
          · exact hTrEp m (by omega) hm e
        · calc time (n + 1) ≤ time first + epochParallelBound H width (Fintype.card Node) ell wireD := hTimeN
            _ ≤ time first + ((rem' + 1 + 1 : Nat) : ℝ≥0) * epochParallelBound H width (Fintype.card Node) ell wireD := by
                apply add_le_add le_rfl
                have h1 : (1 : ℝ≥0) ≤ ((rem' + 1 + 1 : Nat) : ℝ≥0) := by exact_mod_cast Nat.succ_pos (rem' + 1)
                simpa using mul_le_mul_of_nonneg_right h1 zero_le
      · have hdLeH : d ≤ H := reachableWithin i d hFr
        have hLtH : epoch * width < H := lt_of_lt_of_le hGt hdLeH
        have hLtR : epoch < R := by
          dsimp only [R]
          have h1 : (epoch + 1) * width ≤ H + width - 1 := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          have h2 : epoch + 1 ≤ (H + width - 1) / width :=
            (Nat.le_div_iff_mul_le posWidth).mpr h1
          omega
        have hPreNext : ∀ m ≤ next, ∀ e, (transit (r.stateAt m) e).length ≤ 4 * width + 2 := by
          intro m hm e
          by_cases hLeF : m ≤ first
          · exact hPreTr m hLeF e
          · exact hTrEp m (by omega) hm e
        obtain ⟨finishIdx, hNextLe, hFin, hTrAll, hTimeRest⟩ :=
          ih next (epoch + 1) nextDepths nextParents (by omega) nextSeed nextParOnly hPreNext
        refine ⟨finishIdx, by omega, hFin, hTrAll, ?_⟩
        calc time (finishIdx + 1)
            ≤ time next + ((rem' + 1 : Nat) : ℝ≥0) * epochParallelBound H width (Fintype.card Node) ell wireD := hTimeRest
          _ ≤ (time first + epochParallelBound H width (Fintype.card Node) ell wireD) +
                ((rem' + 1 : Nat) : ℝ≥0) * epochParallelBound H width (Fintype.card Node) ell wireD :=
              add_le_add hTimeNext le_rfl
          _ = time first + ((rem' + 1 + 1 : Nat) : ℝ≥0) * epochParallelBound H width (Fintype.card Node) ell wireD := by
              push_cast; ring
  have hInitTr : ∀ m ≤ 0, ∀ e, (transit (r.stateAt m) e).length ≤ 4 * width + 2 := by
    intro m hm e
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
    subst hm0
    have hEmp : transit (r.stateAt 0) e = [] := fair.1.1 (.inr e)
    rw [hEmp]; simp
  obtain ⟨finishIdx, _, hFin, hTrAll, hTime⟩ :=
    hChain R 0 0 (initialDepths root) (fun _ => none) le_rfl (initial_phase_seed fair.1) (fun _ _ => rfl) hInitTr
  exact ⟨finishIdx, hFin, hTrAll, hTime⟩

/-- End-to-end parallel Hybrid BFS elapsed-time theorem (under `WireDeliveryCap` + `WireFlushCap`):
every reachable node `i ∈ frontier G root d` outputs `d` within
`R * epochParallelBound H width N ell wireD + H * (ell + wireD) + ell`,
completely independent of `|E|`! -/
theorem fair_hybrid_bfs_parallel_elapsed_bound {H : Nat} {ell wireD : ℝ≥0}
    (fair : r.IsFairExecution (tasks G root width)) (noStops : NoStops r)
    (clock : r.Admissible (tasks G root width) bound time)
    (caps : LocalTaskCaps G root width bound ell)
    (wire : WireDeliveryCap r time wireD)
    (flush : WireFlushCap r time wireD)
    (posWidth : 0 < width)
    (reachableWithin : ∀ i d, i ∈ frontier G root d → d ≤ H) :
    ∀ i d, i ∈ frontier G root d →
      ∃ j, ∃ t, r.events.get? j = some (.respond i d, t) ∧
        time (j + 1) ≤ time 0 +
          (((H + width - 1) / width + 1 : Nat) : ℝ≥0) *
            epochParallelBound H width (Fintype.card Node) ell wireD +
          (H : ℝ≥0) * (ell + wireD) + ell := by
  obtain ⟨finishIdx, hFin, _, hFinTime⟩ :=
    fair_hybrid_bfs_parallel_finish_bound fair noStops clock caps wire flush posWidth reachableWithin
  have hTerm := terminal_all_reachable_output_within_parallel_bound fair.1 noStops clock
    wire caps.finishCap caps.respondCap hFin reachableWithin
  intro i d hFr
  obtain ⟨j, _, t, hResp, hTimeJ⟩ := hTerm i d hFr
  refine ⟨j, t, hResp, ?_⟩
  calc time (j + 1) ≤ time (finishIdx + 1) + (H : ℝ≥0) * (ell + wireD) + ell := hTimeJ
    _ ≤ (time 0 + (((H + width - 1) / width + 1 : Nat) : ℝ≥0) *
          epochParallelBound H width (Fintype.card Node) ell wireD) +
        (H : ℝ≥0) * (ell + wireD) + ell := add_le_add (add_le_add hFinTime le_rfl) le_rfl

/-- Global per-port transit occupancy bound `≤ 4 * width + 2` for ALL `m : Nat`
(combining pre-finish epoch windows `≤ 4 * width + 2` and post-finish terminal broadcast `≤ 1`). -/
theorem global_transit_length_le
    (fair : r.IsFairExecution (tasks G root width)) (noStops : NoStops r)
    (posWidth : 0 < width) :
    ∀ e m, (transit (r.stateAt m) e).length ≤ 4 * width + 2 := by
  classical
  have run := fair.1
  -- Chain epochs using `fair_actual_epoch_closes` + `epoch_port_traffic_bounds` (no clock needed!)
  -- until `finishedAt r G root finishIdx` (at most `Fintype.card Node` epochs by `budget_until_finish`!):
  have hPre : ∃ finishIdx, finishedAt r G root finishIdx ∧
      ∀ m ≤ finishIdx + 1, ∀ e, (transit (r.stateAt m) e).length ≤ 4 * width + 2 := by
    let unreached := fun (old : Node → Option Nat) =>
      (Finset.univ.filter (fun i : Node => old i = none)).card
    have hChain : ∀ rem (first epoch : Nat) (old : Node → Option Nat) (parents : Node → Option Edge),
        unreached old ≤ rem →
        PhaseSeed G root width r first epoch old parents →
        (∀ m ≤ first, ∀ e, (transit (r.stateAt m) e).length ≤ 4 * width + 2) →
        ∃ finishIdx ≥ first, finishedAt r G root finishIdx ∧
          ∀ m ≤ finishIdx + 1, ∀ e, (transit (r.stateAt m) e).length ≤ 4 * width + 2 := by
      intro rem
      induction rem with
      | zero =>
        intro first epoch old parents hRem0 seed hPreTr
        have oldWithin : ∀ i d, old i = some d → d ≤ (blockAt width epoch).base :=
          fun i d h => ((seed.exactDepths i d).mp h).1
        obtain ⟨nClose, hge, tClose, hEvClose⟩ :=
          fair_actual_epoch_closes fair noStops seed.valid seed.init oldWithin
        have hExK : ∃ k, ∃ t, r.events.get? (first + k) = some (.internal root .close, t) :=
          ⟨nClose - first, tClose, by rw [show first + (nClose - first) = nClose by omega]; exact hEvClose⟩
        let k := Nat.find hExK
        obtain ⟨tK, hEvK⟩ := Nat.find_spec hExK
        have hWin := window_to_first_close run seed hEvK (fun j hj s h => Nat.find_min hExK hj ⟨s, h⟩)
        have hPostClose : r.stateAt (first + (k + 1)) = tK := Path.poststate hEvK
        have hCut : ClosedCut G root (r.stateAt (first + (k + 1))) :=
          hPostClose.symm ▸ actual_close_barrier run noStops seed.valid hWin seed.init seed.exactDepths seed.correctParents hEvK
        have hRunR := (actual_phase_interval run noStops seed.valid hWin (k + 1) le_rfl).running root
        have hDecOr : ∃ uDec, r.events.get? (first + (k + 1)) = some (.internal root .advance, uDec) ∨
            r.events.get? (first + (k + 1)) = some (.internal root .finish, uDec) := by
          rcases fair_barrier_decides fair noStops (first + (k + 1)) hCut hRunR with ⟨u, h⟩ | ⟨u, h⟩
          · exact ⟨u, Or.inl h⟩
          · exact ⟨u, Or.inr h⟩
        obtain ⟨uDec, hDec⟩ := hDecOr
        have hTrEp : ∀ m, first ≤ m → m ≤ first + (k + 1) + 1 → ∀ e,
            (transit (r.stateAt m) e).length ≤ 4 * width + 2 := by
          intro m hm1 hm2 e
          by_cases hEnd : m = first + (k + 1) + 1
          · subst hEnd
            have hPostD : r.stateAt (first + (k + 1) + 1) = uDec := by
              rcases hDec with hA | hF
              · simp [Path.stateAt, hA]
              · simp [Path.stateAt, hF]
            have hEqTr : transit uDec e = transit (r.stateAt (first + (k + 1))) e := by
              rcases hDec with hA | hF
              · exact fifo_other_action' (e := e) (run.2 _ _ _ hA) (fun _ => ⟨by simp, by simp⟩)
              · exact fifo_other_action' (e := e) (run.2 _ _ _ hF) (fun _ => ⟨by simp, by simp⟩)
            rw [hPostD, hEqTr, hCut.empty e]; simp
          · have hBnd := (epoch_port_traffic_bounds run noStops seed.valid hWin seed.init oldWithin posWidth e).2.2.2
              (m - first) (by omega)
            rw [show first + (m - first) = m by omega] at hBnd; exact hBnd
        rcases hDec with hAdv | hFin
        · exfalso
          have hFlag := actual_close_flag_iff_growth run noStops seed.valid hWin seed.init seed.initialBits
            seed.exactDepths seed.correctParents hEvK
          have hFoundT : (node tK root).found = true := by
            rw [← hPostClose]; exact (actor_step (run.2 _ _ _ hAdv)).2.2.2.2.2.1
          obtain ⟨i, d, hGt, _, hFr⟩ := hFlag.mp hFoundT
          have hNone : old i = none := by
            cases hO : old i with
            | none => rfl
            | some d0 =>
              have hEx := (seed.exactDepths i d0).mp hO
              exact absurd hEx.2.1 (hFr.2 d0 (by omega))
          have hPos : 0 < unreached old := Finset.card_pos.mpr ⟨i, by simp [hNone]⟩
          omega
        · have hSnap := actual_close_snapshot run noStops seed.valid hWin seed.init
            seed.exactDepths seed.correctParents hEvK
          have hCov := actual_close_then_finish_covers run noStops seed.valid hWin seed.init
            seed.initialBits seed.exactDepths seed.correctParents posWidth hEvK hFin
          have hPostClose : r.stateAt (first + (k + 1)) = tK := Path.poststate hEvK
          have hStab := actual_phase_interval run noStops seed.valid hWin (k + 1) le_rfl
          have hCloseMove := run.2 _ _ _ hEvK
          have hRootUpd := (close_local_update hCloseMove).2
          have hLocEq : ∀ i,
              (node (r.stateAt (first + (k + 1))) i).core.search.work.distance =
                (node (r.stateAt (first + k)) i).core.search.work.distance ∧
              (node (r.stateAt (first + (k + 1))) i).core.search.work.parent =
                (node (r.stateAt (first + k)) i).core.search.work.parent ∧
              (node (r.stateAt (first + (k + 1))) i).core.children =
                (node (r.stateAt (first + k)) i).core.children ∧
              (node (r.stateAt (first + (k + 1))) i).epoch =
                (node (r.stateAt (first + k)) i).epoch := by
            intro i; rw [hPostClose]
            by_cases hi : root = i
            · subst hi; rw [hRootUpd]; exact ⟨rfl, rfl, rfl, rfl⟩
            · rw [other_endpoint hCloseMove (show actor G (.internal root .close : Act Node Edge) ≠ i from hi)]
              exact ⟨rfl, rfl, rfl, rfl⟩
          refine ⟨first + (k + 1), by omega, ⟨⟨uDec, hFin⟩, ⟨?_, ?_, ?_⟩, hCut, hStab.running, ?_⟩, ?_⟩
          · intro i d; rw [(hLocEq i).1]
            constructor
            · intro h; exact ((hSnap.1 i d).mp h).2
            · intro hFr
              obtain ⟨d', hd'Le, hW'⟩ := hCov i d hFr.1
              have hEqD : d ≤ d' := by by_contra hGt; push Not at hGt; exact hFr.2 d' hGt hW'
              exact (hSnap.1 i d).mpr ⟨hEqD.trans (hd'Le.trans (Nat.le_add_right _ _)), hFr⟩
          · intro i d hD; change (node (r.stateAt (first + (k + 1))) i).core.search.work.distance = some (d + 1) at hD
            rw [(hLocEq i).1] at hD
            obtain ⟨e, hPar, hTgt, hSrcD⟩ := hSnap.2.1 i d hD
            exact ⟨e, by simpa only [(hLocEq i).2.1] using hPar, hTgt, by simpa only [(hLocEq (G.source e)).1] using hSrcD⟩
          · intro e; rw [(hLocEq (G.source e)).2.2.1, (hLocEq (G.target e)).2.1]; exact hSnap.2.2.1 e
          · intro i d hD
            have hBefore := actual_phase_interval run noStops seed.valid hWin k (Nat.le_succ _)
            rw [hStab.rootEpoch, (hLocEq i).2.2.2]
            have hPrevD : (node (r.stateAt (first + k)) i).core.search.work.distance = some d := by
              rw [← (hLocEq i).1]; exact hD
            obtain ⟨hIn, hLayer⟩ := (hSnap.1 i d).mp hPrevD
            have hBit : (node tK root).found = false := by
              rw [← hPostClose]; exact (actor_step (run.2 _ _ _ hFin)).2.2.2.2.2.1
            have hGrowth := actual_close_flag_iff_growth run noStops seed.valid hWin seed.init seed.initialBits
              seed.exactDepths seed.correctParents hEvK
            have hOldB : d ≤ (blockAt width epoch).base := by
              by_contra! hBey
              have hY := hGrowth.mpr ⟨i, d, hBey, hIn, hLayer⟩
              rw [hBit] at hY; cases hY
            have hKnownOld := (seed.exactDepths i d).mpr ⟨hOldB, hLayer⟩
            have hReach := Integrated.recorded_old_vertex_in_tree
              (fun j d0 h0 => ((seed.exactDepths j d0).mp h0).2) seed.correctParents hKnownOld
            obtain ⟨path0, legal0, nonstop0, matching0, report0⟩ :=
              actual_close_projects_to_report run noStops seed.valid hWin seed.init hEvK
            have hSt := Integrated.report_old_tree_started legal0 nonstop0 report0 hReach
            rw [matching0] at hSt
            change (phaseView epoch (node (r.stateAt (first + k)) i)).core.search.started = true at hSt
            by_contra hDiff
            have hOlder : (node (r.stateAt (first + k)) i).epoch < epoch := lt_of_le_of_ne (hBefore.epochBound i) hDiff
            simp [phaseView, hOlder, reset] at hSt
          · intro m hm e
            by_cases hLeF : m ≤ first
            · exact hPreTr m hLeF e
            · exact hTrEp m (by omega) hm e
      | succ rem' ih =>
        intro first epoch old parents hRem seed hPreTr
        have oldWithin : ∀ i d, old i = some d → d ≤ (blockAt width epoch).base :=
          fun i d h => ((seed.exactDepths i d).mp h).1
        obtain ⟨nClose, hge, tClose, hEvClose⟩ :=
          fair_actual_epoch_closes fair noStops seed.valid seed.init oldWithin
        have hExK : ∃ k, ∃ t, r.events.get? (first + k) = some (.internal root .close, t) :=
          ⟨nClose - first, tClose, by rw [show first + (nClose - first) = nClose by omega]; exact hEvClose⟩
        let k := Nat.find hExK
        obtain ⟨tK, hEvK⟩ := Nat.find_spec hExK
        have hWin := window_to_first_close run seed hEvK (fun j hj s h => Nat.find_min hExK hj ⟨s, h⟩)
        have hPostClose : r.stateAt (first + (k + 1)) = tK := Path.poststate hEvK
        have hCut : ClosedCut G root (r.stateAt (first + (k + 1))) :=
          hPostClose.symm ▸ actual_close_barrier run noStops seed.valid hWin seed.init seed.exactDepths seed.correctParents hEvK
        have hRunR := (actual_phase_interval run noStops seed.valid hWin (k + 1) le_rfl).running root
        have hDecOr : ∃ uDec, r.events.get? (first + (k + 1)) = some (.internal root .advance, uDec) ∨
            r.events.get? (first + (k + 1)) = some (.internal root .finish, uDec) := by
          rcases fair_barrier_decides fair noStops (first + (k + 1)) hCut hRunR with ⟨u, h⟩ | ⟨u, h⟩
          · exact ⟨u, Or.inl h⟩
          · exact ⟨u, Or.inr h⟩
        obtain ⟨uDec, hDec⟩ := hDecOr
        have hTrEp : ∀ m, first ≤ m → m ≤ first + (k + 1) + 1 → ∀ e,
            (transit (r.stateAt m) e).length ≤ 4 * width + 2 := by
          intro m hm1 hm2 e
          by_cases hEnd : m = first + (k + 1) + 1
          · subst hEnd
            have hPostD : r.stateAt (first + (k + 1) + 1) = uDec := by
              rcases hDec with hA | hF
              · simp [Path.stateAt, hA]
              · simp [Path.stateAt, hF]
            have hEqTr : transit uDec e = transit (r.stateAt (first + (k + 1))) e := by
              rcases hDec with hA | hF
              · exact fifo_other_action' (e := e) (run.2 _ _ _ hA) (fun _ => ⟨by simp, by simp⟩)
              · exact fifo_other_action' (e := e) (run.2 _ _ _ hF) (fun _ => ⟨by simp, by simp⟩)
            rw [hPostD, hEqTr, hCut.empty e]; simp
          · have hBnd := (epoch_port_traffic_bounds run noStops seed.valid hWin seed.init oldWithin posWidth e).2.2.2
              (m - first) (by omega)
            rw [show first + (m - first) = m by omega] at hBnd; exact hBnd
        rcases hDec with hAdv | hFin
        · have hNext := actual_close_then_advance run noStops seed.valid hWin seed.init
            seed.exactDepths seed.correctParents hEvK hAdv
          have hPostAdv : r.stateAt (first + (k + 1) + 1) = uDec := by simp [Path.stateAt, hAdv]
          have hDisc := actual_advance_discovery_empty run hAdv hCut.empty
          rw [(actual_phase_interval run noStops seed.valid hWin (k + 1) le_rfl).rootEpoch] at hDisc
          have hFlag := actual_close_flag_iff_growth run noStops seed.valid hWin seed.init seed.initialBits
            seed.exactDepths seed.correctParents hEvK
          have hFoundT : (node tK root).found = true := by
            rw [← hPostClose]; exact (actor_step (run.2 _ _ _ hAdv)).2.2.2.2.2.1
          obtain ⟨iNew, dNew, hGtNew, hLimNew, hFrNew⟩ := hFlag.mp hFoundT
          have hDecUnr : unreached (fun i => (node (r.stateAt (first + k)) i).core.search.work.distance) < unreached old := by
            apply Finset.card_lt_card
            refine Finset.ssubset_iff_subset_ne.mpr ⟨fun j hj => ?_, fun hEq => ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
              cases hO : old j with
              | none => rfl
              | some d0 =>
                have hEx := (seed.exactDepths j d0).mp hO
                have hSome := (hNext.2.2.1 j d0).mpr ⟨hEx.1.trans (by simp [blockAt, Nat.add_mul]), hEx.2⟩
                dsimp only at hSome; rw [hj] at hSome; cases hSome
            · have hInOld : iNew ∈ Finset.univ.filter (fun j : Node => old j = none) := by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                cases hO : old iNew with
                | none => rfl
                | some d0 => exact absurd ((seed.exactDepths iNew d0).mp hO).2.1 (hFrNew.2 d0 (by have := ((seed.exactDepths iNew d0).mp hO).1; omega))
              rw [← hEq] at hInOld
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hInOld
              have hSome := (hNext.2.2.1 iNew dNew).mpr ⟨by simp only [blockAt, Block.limit, Nat.add_mul, Nat.one_mul] at hLimNew ⊢; omega, hFrNew⟩
              dsimp only at hSome; rw [hInOld] at hSome; cases hSome
          have hPreNext : ∀ m ≤ first + (k + 1) + 1, ∀ e, (transit (r.stateAt m) e).length ≤ 4 * width + 2 := by
            intro m hm e
            by_cases hLeF : m ≤ first
            · exact hPreTr m hLeF e
            · exact hTrEp m (by omega) hm e
          obtain ⟨finishIdx, hgeF, hFin, hTrAll⟩ :=
            ih (first + (k + 1) + 1) (epoch + 1)
              (fun i => (node (r.stateAt (first + k)) i).core.search.work.distance)
              (fun i => (node (r.stateAt (first + k)) i).core.search.work.parent)
              (by omega)
              ⟨hPostAdv.symm ▸ hNext.1, hPostAdv.symm ▸ hNext.2.1, hPostAdv.symm ▸ hDisc,
                hNext.2.2.1, hNext.2.2.2⟩
              hPreNext
          exact ⟨finishIdx, by omega, hFin, hTrAll⟩
        · have hSnap := actual_close_snapshot run noStops seed.valid hWin seed.init
            seed.exactDepths seed.correctParents hEvK
          have hCov := actual_close_then_finish_covers run noStops seed.valid hWin seed.init
            seed.initialBits seed.exactDepths seed.correctParents posWidth hEvK hFin
          have hPostClose : r.stateAt (first + (k + 1)) = tK := Path.poststate hEvK
          have hStab := actual_phase_interval run noStops seed.valid hWin (k + 1) le_rfl
          have hCloseMove := run.2 _ _ _ hEvK
          have hRootUpd := (close_local_update hCloseMove).2
          have hLocEq : ∀ i,
              (node (r.stateAt (first + (k + 1))) i).core.search.work.distance =
                (node (r.stateAt (first + k)) i).core.search.work.distance ∧
              (node (r.stateAt (first + (k + 1))) i).core.search.work.parent =
                (node (r.stateAt (first + k)) i).core.search.work.parent ∧
              (node (r.stateAt (first + (k + 1))) i).core.children =
                (node (r.stateAt (first + k)) i).core.children ∧
              (node (r.stateAt (first + (k + 1))) i).epoch =
                (node (r.stateAt (first + k)) i).epoch := by
            intro i; rw [hPostClose]
            by_cases hi : root = i
            · subst hi; rw [hRootUpd]; exact ⟨rfl, rfl, rfl, rfl⟩
            · rw [other_endpoint hCloseMove (show actor G (.internal root .close : Act Node Edge) ≠ i from hi)]
              exact ⟨rfl, rfl, rfl, rfl⟩
          refine ⟨first + (k + 1), by omega, ⟨⟨uDec, hFin⟩, ⟨?_, ?_, ?_⟩, hCut, hStab.running, ?_⟩, ?_⟩
          · intro i d; rw [(hLocEq i).1]
            constructor
            · intro h; exact ((hSnap.1 i d).mp h).2
            · intro hFr
              obtain ⟨d', hd'Le, hW'⟩ := hCov i d hFr.1
              have hEqD : d ≤ d' := by by_contra hGt; push Not at hGt; exact hFr.2 d' hGt hW'
              exact (hSnap.1 i d).mpr ⟨hEqD.trans (hd'Le.trans (Nat.le_add_right _ _)), hFr⟩
          · intro i d hD; change (node (r.stateAt (first + (k + 1))) i).core.search.work.distance = some (d + 1) at hD
            rw [(hLocEq i).1] at hD
            obtain ⟨e, hPar, hTgt, hSrcD⟩ := hSnap.2.1 i d hD
            exact ⟨e, by simpa only [(hLocEq i).2.1] using hPar, hTgt, by simpa only [(hLocEq (G.source e)).1] using hSrcD⟩
          · intro e; rw [(hLocEq (G.source e)).2.2.1, (hLocEq (G.target e)).2.1]; exact hSnap.2.2.1 e
          · intro i d hD
            have hBefore := actual_phase_interval run noStops seed.valid hWin k (Nat.le_succ _)
            rw [hStab.rootEpoch, (hLocEq i).2.2.2]
            have hPrevD : (node (r.stateAt (first + k)) i).core.search.work.distance = some d := by
              rw [← (hLocEq i).1]; exact hD
            obtain ⟨hIn, hLayer⟩ := (hSnap.1 i d).mp hPrevD
            have hBit : (node tK root).found = false := by
              rw [← hPostClose]; exact (actor_step (run.2 _ _ _ hFin)).2.2.2.2.2.1
            have hGrowth := actual_close_flag_iff_growth run noStops seed.valid hWin seed.init seed.initialBits
              seed.exactDepths seed.correctParents hEvK
            have hOldB : d ≤ (blockAt width epoch).base := by
              by_contra! hBey
              have hY := hGrowth.mpr ⟨i, d, hBey, hIn, hLayer⟩
              rw [hBit] at hY; cases hY
            have hKnownOld := (seed.exactDepths i d).mpr ⟨hOldB, hLayer⟩
            have hReach := Integrated.recorded_old_vertex_in_tree
              (fun j d0 h0 => ((seed.exactDepths j d0).mp h0).2) seed.correctParents hKnownOld
            obtain ⟨path0, legal0, nonstop0, matching0, report0⟩ :=
              actual_close_projects_to_report run noStops seed.valid hWin seed.init hEvK
            have hSt := Integrated.report_old_tree_started legal0 nonstop0 report0 hReach
            rw [matching0] at hSt
            change (phaseView epoch (node (r.stateAt (first + k)) i)).core.search.started = true at hSt
            by_contra hDiff
            have hOlder : (node (r.stateAt (first + k)) i).epoch < epoch := lt_of_le_of_ne (hBefore.epochBound i) hDiff
            simp [phaseView, hOlder, reset] at hSt
          · intro m hm e
            by_cases hLeF : m ≤ first
            · exact hPreTr m hLeF e
            · exact hTrEp m (by omega) hm e
    have hInitTr : ∀ m ≤ 0, ∀ e, (transit (r.stateAt m) e).length ≤ 4 * width + 2 := by
      intro m hm e; have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm; subst hm0
      rw [show transit (r.stateAt 0) e = [] from run.1 (.inr e)]; simp
    obtain ⟨finishIdx, _, hFin, hTrPre⟩ :=
      hChain (Fintype.card Node) 0 0 (initialDepths root) (fun _ => none)
        (Finset.card_filter_le _ _) (initial_phase_seed run) hInitTr
    exact ⟨finishIdx, hFin, hTrPre⟩
  obtain ⟨finishIdx, hFin, hTrPre⟩ := hPre
  obtain ⟨⟨tFin, hEvFin⟩, _, hCut, _, _⟩ := hFin
  intro e m
  by_cases hLe : m ≤ finishIdx + 1
  · exact hTrPre m hLe e
  · -- Post-finish: `transit (r.stateAt (finishIdx + 1)) e = []`, and at most 1 send on `e` in `[finishIdx + 1, m)`!
    have hEmp1 : transit (r.stateAt (finishIdx + 1)) e = [] := by
      have hPostF : r.stateAt (finishIdx + 1) = tFin := by simp [Path.stateAt, hEvFin]
      rw [hPostF, fifo_other_action' (e := e) (run.2 _ _ _ hEvFin) (fun _ => ⟨by simp, by simp⟩), hCut.empty e]
    -- Count sends on `e` in `[finishIdx + 1, k)` vs `(transit (r.stateAt k) e).length`:
    have hPostLe : ∀ k, finishIdx + 1 ≤ k → (transit (r.stateAt k) e).length ≤ 1 := by
      intro k hk
      -- By `terminal_send_at_most_once`, at most 1 send on `e` occurs at `j > finishIdx`!
      -- Track: either no send on `e` in `[finishIdx + 1, k)` (so `transit = []`), or `length ≤ 1`!
      have hInv : ∀ t, finishIdx + 1 ≤ t →
          ((∀ j, finishIdx < j → j < t → ∀ p u, r.events.get? j ≠ some (.send e p, u)) ∧
            transit (r.stateAt t) e = []) ∨
          ((∃ j, finishIdx < j ∧ j < t ∧ ∃ p u, r.events.get? j = some (.send e p, u)) ∧
            (transit (r.stateAt t) e).length ≤ 1) := by
        intro t ht
        induction t, ht using Nat.le_induction with
        | base => exact Or.inl ⟨fun j h1 h2 => by omega, hEmp1⟩
        | succ t' ht' ih =>
          cases hEv : r.events.get? t' with
          | none =>
            have hSt : r.stateAt (t' + 1) = r.stateAt t' := by simp [Path.stateAt, hEv]
            rw [hSt]
            rcases ih with ⟨hNo, hE⟩ | ⟨⟨j, h1, h2, p, u, hJ⟩, hL⟩
            · exact Or.inl ⟨fun j h1 h2 p u hJ => by
                by_cases hEq : j = t'
                · subst hEq; rw [hEv] at hJ; cases hJ
                · exact hNo j h1 (by omega) p u hJ, hE⟩
            · exact Or.inr ⟨⟨j, h1, by omega, p, u, hJ⟩, hL⟩
          | some ev =>
            rcases ev with ⟨a, u⟩
            have hPost : r.stateAt (t' + 1) = u := by simp [Path.stateAt, hEv]
            have hStep := run.2 t' a u hEv
            rw [hPost]
            cases a with
            | invoke _ x => exact x.elim
            | internal _ _ | respond _ _ | stop _ =>
              rw [fifo_other_action' (e := e) hStep (fun _ => ⟨by simp, by simp⟩)]
              rcases ih with ⟨hNo, hE⟩ | ⟨⟨j, h1, h2, p, v, hJ⟩, hL⟩
              · exact Or.inl ⟨fun j h1 h2 p v hJ => by
                  by_cases hEq : j = t'
                  · subst hEq; rw [hEv] at hJ; cases hJ
                  · exact hNo j h1 (by omega) p v hJ, hE⟩
              · exact Or.inr ⟨⟨j, h1, by omega, p, v, hJ⟩, hL⟩
            | receive e' p' =>
              by_cases hEE : e' = e
              · subst hEE
                have hPop := fifo_received_head' hStep
                rcases ih with ⟨_, hE⟩ | ⟨⟨j, h1, h2, p, v, hJ⟩, hL⟩
                · rw [hE] at hPop; cases hPop
                · exact Or.inr ⟨⟨j, h1, by omega, p, v, hJ⟩, by
                    have hLen := congrArg List.length hPop; simp at hLen; omega⟩
              · rw [fifo_other_action' hStep (fun _ => ⟨by simp, fun h => hEE (by injection h)⟩)]
                rcases ih with ⟨hNo, hE⟩ | ⟨⟨j, h1, h2, p, v, hJ⟩, hL⟩
                · exact Or.inl ⟨fun j h1 h2 p v hJ => by
                    by_cases hEq : j = t'
                    · subst hEq; rw [hEv] at hJ; cases hJ
                    · exact hNo j h1 (by omega) p v hJ, hE⟩
                · exact Or.inr ⟨⟨j, h1, by omega, p, v, hJ⟩, hL⟩
            | send e' p' =>
              by_cases hEE : e' = e
              · subst hEE
                have hApp := fifo_appended' hStep
                rcases ih with ⟨_, hE⟩ | ⟨⟨j, h1, h2, p, v, hJ⟩, _⟩
                · exact Or.inr ⟨⟨t', by omega, Nat.lt_succ_self t', p', u, hEv⟩, by rw [hApp, hE]; simp⟩
                · exfalso
                  have hTermJ := terminal_from_root_finish run noStops hEvFin hCut j (by omega : finishIdx < j)
                  have hKindJ := terminal_step_kind hTermJ (run.2 _ _ _ hJ) (fun x hS => noStops _ x _ (hS ▸ hJ))
                  have hTermT := terminal_from_root_finish run noStops hEvFin hCut t' (by omega : finishIdx < t')
                  have hKindT := terminal_step_kind hTermT hStep (fun x hS => noStops _ x _ (hS ▸ hEv))
                  cases hKindJ with
                  | send _ tagJ _ =>
                    cases hKindT with
                    | send _ tagT _ =>
                      exact terminal_send_at_most_once run noStops hEvFin hCut h1 (by omega) hJ hEv
              · rw [fifo_other_action' hStep (fun _ => ⟨fun h => hEE (by injection h), by simp⟩)]
                rcases ih with ⟨hNo, hE⟩ | ⟨⟨j, h1, h2, p, v, hJ⟩, hL⟩
                · exact Or.inl ⟨fun j h1 h2 p v hJ => by
                    by_cases hEq : j = t'
                    · subst hEq; rw [hEv] at hJ; cases hJ
                      exact hEE rfl
                    · exact hNo j h1 (by omega) p v hJ, hE⟩
                · exact Or.inr ⟨⟨j, h1, by omega, p, v, hJ⟩, hL⟩
      rcases hInv k hk with ⟨_, hE⟩ | ⟨_, hL⟩
      · rw [hE]; simp
      · exact hL
    have h1 := hPostLe m (by omega); omega

/-- Concrete FIFO-cap corollary: given concrete local task caps `≤ ell` and concrete
FIFO head-delivery task caps `≤ d_wire` (NO abstract `WireDeliveryCap` or `WireFlushCap`
premise!), every reachable node `i ∈ frontier G root d` outputs `d` within:
`R * epochParallelBound H width N ell ((4 * width + 2) * d_wire) + H * (ell + (4 * width + 2) * d_wire) + ell`,
completely independent of `|E|`! -/
theorem fair_hybrid_bfs_parallel_elapsed_bound_of_fifo_cap {H : Nat} {ell d_wire : ℝ≥0}
    (fair : r.IsFairExecution (tasks G root width)) (noStops : NoStops r)
    (clock : r.Admissible (tasks G root width) bound time)
    (caps : LocalTaskCaps G root width bound ell)
    (fifoCap : ∀ e : Edge, ∃ b, bound ⟨.inr e, ()⟩ = some b ∧ b.val ≤ d_wire)
    (posWidth : 0 < width)
    (reachableWithin : ∀ i d, i ∈ frontier G root d → d ≤ H) :
    let wireD : ℝ≥0 := ((4 * width + 2 : Nat) : ℝ≥0) * d_wire
    ∀ i d, i ∈ frontier G root d →
      ∃ j, ∃ t, r.events.get? j = some (.respond i d, t) ∧
        time (j + 1) ≤ time 0 +
          (((H + width - 1) / width + 1 : Nat) : ℝ≥0) *
            epochParallelBound H width (Fintype.card Node) ell wireD +
          (H : ℝ≥0) * (ell + wireD) + ell := by
  have hGlobTr := global_transit_length_le fair noStops posWidth
  have hWire := wire_delivery_cap_of_fifo_cap fair.1 clock hGlobTr fifoCap
  have hFlush := wire_flush_cap_of_fifo_cap fair.1 clock hGlobTr fifoCap
  exact fair_hybrid_bfs_parallel_elapsed_bound fair noStops clock caps hWire hFlush posWidth reachableWithin

end GlobalParallelTime


end DistributedAlgorithms.HybridBFS.Epochs

