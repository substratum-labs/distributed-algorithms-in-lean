import DistributedAlgorithms.IOA.AsyncHybridBFSEpochWindowCost
import DistributedAlgorithms.IOA.AsyncHybridBFSEpochEnabled
import DistributedAlgorithms.IOA.AsyncHybridBFSTerminalParallelTime

namespace DistributedAlgorithms.HybridBFS.Epochs

open IOA
open AsyncSpanningTree (Wiring)
open scoped NNReal

section IntegratedPortBounds

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {b : Block}
variable {old : Node → Option Nat} {parents : Node → Option Edge}
variable {r : Path (Integrated.Config Node Edge) (Integrated.Act Node Edge)}

@[simp] private def isSendMatch (e : Edge) (keep : Integrated.Frame → Bool) :
    Integrated.Act Node Edge → Bool
  | .send e' f => decide (e' = e) && keep f
  | _ => false

private lemma word_rank_succ (f : Nat → Bool) (n : Nat) :
    Word.rank f (n + 1) = Word.rank f n + if f n then 1 else 0 := rfl

private lemma word_rank_mono (f : Nat → Bool) {m n : Nat} (h : m ≤ n) :
    Word.rank f m ≤ Word.rank f n := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => rw [word_rank_succ]; omega

omit [DecidableEq Edge] in
private lemma acceptSearch_port_search_budget (i : Node) (incoming port : Edge)
    (frame : HybridBFS.Frame) (s : DelayedSeed.LocalState Edge) :
    ((DelayedSeed.acceptSearch G i b incoming frame s).work.pending port).length +
      HybridBFS.remaining b (DelayedSeed.acceptSearch G i b incoming frame s).work.distance ≤
      (s.work.pending port).length + HybridBFS.remaining b s.work.distance := by
  unfold DelayedSeed.acceptSearch
  exact HybridBFS.receive_preserves_port_budget i b incoming port frame s.work

private lemma acceptSearch_port_reg_budget (i : Node) (incoming port : Edge)
    (frame : HybridBFS.Frame) (s : Integrated.LocalState Edge) :
    let next := DelayedSeed.acceptSearch G i b incoming frame s.search
    let before : Registration.Local Edge := ⟨s.search.work.parent, s.children, s.registrationPending⟩
    let updated := Registration.changeParent G i next.work.parent before
    (updated.pending port).length + HybridBFS.remaining b next.work.distance ≤
      (s.registrationPending port).length + HybridBFS.remaining b s.search.work.distance := by
  dsimp only
  unfold DelayedSeed.acceptSearch HybridBFS.receive
  dsimp only
  by_cases hIn : frame.base = b.base ∧ b.base < frame.distance + 1 ∧ frame.distance + 1 ≤ b.limit ∧
      HybridBFS.Better (frame.distance + 1) s.search.work.distance
  · simp only [hIn.1, hIn.2.1, hIn.2.2.1, hIn.2.2.2, and_self, ↓reduceIte]
    have hDec : HybridBFS.remaining b (some (frame.distance + 1)) + 1 ≤
        HybridBFS.remaining b s.search.work.distance := by
      rcases hIn with ⟨_, _, hLim, hBet⟩
      cases hD : s.search.work.distance with
      | none =>
        simp only [HybridBFS.remaining, Block.limit] at hLim ⊢
        omega
      | some d0 =>
        rw [hD] at hBet
        simp only [HybridBFS.Better] at hBet
        simp only [HybridBFS.remaining] at hLim ⊢
        omega
    unfold Registration.changeParent
    split_ifs
    · dsimp only
      split_ifs <;> simp only [List.length_append, List.length_singleton, List.length_nil] <;> omega
    · dsimp only; omega
  · simp only [hIn, ↓reduceIte]
    unfold Registration.changeParent
    simp

omit [DecidableEq Edge] in
private lemma acceptSearch_preserves_old_distance (i : Node) (incoming : Edge)
    (frame : HybridBFS.Frame) (s : DelayedSeed.LocalState Edge) {d : Nat}
    (hOld : s.work.distance = some d) (hLe : d ≤ b.base) :
    DelayedSeed.acceptSearch G i b incoming frame s = s := by
  unfold DelayedSeed.acceptSearch
  rw [HybridBFS.settled_distance_unchanged i b incoming frame s.work hOld hLe]

/-- Per-port search send + pending + remaining-slot potential in `Integrated`. -/
private def portSearchPotential (b : Block) (old : Node → Option Nat)
    (r : Path (Integrated.Config Node Edge) (Integrated.Act Node Edge))
    (e : Edge) (n : Nat) : Nat :=
  let st := Integrated.node (r.stateAt n) (G.source e)
  Integrated.sentOn e Integrated.isSearchFrame r n +
    (st.search.work.pending e).length +
    HybridBFS.remaining b st.search.work.distance +
    (if st.search.started = false ∧ old (G.source e) = some b.base ∧ 0 < b.width then 1 else 0)

/-- In any `Integrated` execution, at most `b.width` search frames can ever be
sent or queued on any single directed port `e` (assuming `0 < b.width` and `oldWithin`). -/
theorem integrated_port_search_budget
    (run : r.IsExecution (Integrated.network G root b old parents))
    (oldWithin : ∀ i d, old i = some d → d ≤ b.base)
    (posWidth : 0 < b.width) (e : Edge) (n : Nat) :
    Integrated.sentOn e Integrated.isSearchFrame r n +
      ((Integrated.node (r.stateAt n) (G.source e)).search.work.pending e).length ≤ b.width := by
  have hMono : ∀ k, portSearchPotential (G := G) b old r e k ≤ b.width := by
    intro k
    induction k with
    | zero =>
      have hInit : Integrated.node (r.stateAt 0) (G.source e) =
          Integrated.makeInitial G old parents (G.source e) := run.1 (.inl (G.source e))
      unfold portSearchPotential
      rw [hInit]
      change 0 + 0 + HybridBFS.remaining b (old (G.source e)) + _ ≤ b.width
      cases hOld : old (G.source e) with
      | none => simp [HybridBFS.remaining]
      | some d =>
        have hLe := oldWithin (G.source e) d hOld
        have hRem0 : HybridBFS.remaining b (some d) = 0 := by simp [HybridBFS.remaining]; omega
        rw [hRem0]; split_ifs <;> omega
    | succ k ih =>
      cases hEv : r.events.get? k with
      | none =>
        have hSt : r.stateAt (k + 1) = r.stateAt k := by simp [Path.stateAt, hEv]
        unfold portSearchPotential at ih ⊢
        simpa [hSt, Integrated.sentOn, Word.rank, hEv] using ih
      | some ev =>
        rcases ev with ⟨act, u⟩
        have hPost : r.stateAt (k + 1) = u := by simp [Path.stateAt, hEv]
        have hPart : Participates (Integrated.process G root b old parents (G.source e))
            (Integrated.node (r.stateAt k) (G.source e)) act (Integrated.node u (G.source e)) :=
          (run.2 k act u hEv).2 (.inl (G.source e))
        have hSentStep : Integrated.sentOn e Integrated.isSearchFrame r (k + 1) =
            Integrated.sentOn e Integrated.isSearchFrame r k +
              if isSendMatch e Integrated.isSearchFrame act then 1 else 0 := by
          unfold Integrated.sentOn
          rw [word_rank_succ, hEv]
          cases act with
          | send e' f =>
            by_cases hEq : e' = e <;> by_cases hF : Integrated.isSearchFrame f = true <;>
              simp [hEq, hF]
          | _ => simp
        unfold Participates at hPart
        split at hPart
        · next hAbs =>
          have hNotSend : isSendMatch e Integrated.isSearchFrame act = false := by
            cases act with
            | send e' f =>
              by_cases hEq : e' = e
              · subst hEq
                simp [Integrated.process, PointToPoint.role, PointToPoint.control] at hAbs
              · simp [hEq]
            | _ => rfl
          unfold portSearchPotential at ih ⊢
          rw [hPost, show Integrated.node u (G.source e) = Integrated.node (r.stateAt k) (G.source e) from hPart,
            hSentStep, hNotSend]
          simpa using ih
        · cases act with
          | invoke _ x => exact x.elim
          | stop _ =>
            rcases hPart with ⟨_, hEq⟩
            unfold portSearchPotential at ih ⊢
            rw [hPost, show Integrated.node u (G.source e) = _ from hEq, hSentStep]; simpa using ih
          | respond _ x =>
            cases x
            rcases hPart with ⟨_, _, _, _, _, _, hEq⟩
            unfold portSearchPotential at ih ⊢
            rw [hPost, show Integrated.node u (G.source e) = _ from hEq, hSentStep]; simpa using ih
          | internal j c =>
            cases c with
            | begin =>
              rcases hPart with ⟨_, _, _, hNotSt, hEq⟩
              unfold portSearchPotential at ih ⊢
              rw [hPost, show Integrated.node u (G.source e) = _ from hEq, hSentStep]
              simp only [isSendMatch, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
                Integrated.activate, hNotSt]
              unfold DelayedSeed.activate DelayedSeed.project HybridBFS.advertise Block.limit
              by_cases hEqBase : old (G.source e) = some b.base
              · simp [hEqBase, hNotSt, posWidth] at ih ⊢; omega
              · simp [hEqBase, hNotSt] at ih ⊢; omega
            | release =>
              rcases hPart with ⟨_, _, _, _, _, _, hEq⟩
              unfold portSearchPotential at ih ⊢
              rw [hPost, show Integrated.node u (G.source e) = _ from hEq, hSentStep]; simpa using ih
          | send e' f =>
            cases f with
            | acknowledgment =>
              rcases hPart with ⟨_, _, _, hEq⟩
              unfold portSearchPotential at ih ⊢
              rw [hPost, show Integrated.node u (G.source e) = _ from hEq, hSentStep]
              simpa [Integrated.isSearchFrame] using ih
            | work job =>
              cases job with
              | wake _ =>
                rcases hPart with ⟨_, _, _, _, _, hEq⟩
                unfold portSearchPotential at ih ⊢
                rw [hPost, show Integrated.node u (G.source e) = _ from hEq, hSentStep]
                simpa [Integrated.isSearchFrame] using ih
              | register _ =>
                rcases hPart with ⟨_, _, _, _, _, hEq⟩
                unfold portSearchPotential at ih ⊢
                rw [hPost, show Integrated.node u (G.source e) = _ from hEq, hSentStep]
                simpa [Integrated.isSearchFrame] using ih
              | search frame =>
                rcases hPart with ⟨_, _, _, tail, hHd, hEq⟩
                unfold portSearchPotential at ih ⊢
                rw [hPost, show Integrated.node u (G.source e) = _ from hEq, hSentStep]
                by_cases hEqE : e' = e
                · subst hEqE
                  simp only [isSendMatch, decide_true, Integrated.isSearchFrame, Bool.and_self,
                    ↓reduceIte, Function.update_self]
                  dsimp only at ih
                  rw [hHd, List.length_cons] at ih
                  omega
                · simp only [isSendMatch, hEqE, decide_false, Bool.false_and, Bool.false_eq_true,
                    ↓reduceIte, Nat.add_zero, Function.update_of_ne (Ne.symm hEqE)]
                  exact ih
          | receive e' f =>
            cases f with
            | acknowledgment =>
              rcases hPart with ⟨_, hEq⟩
              unfold portSearchPotential at ih ⊢
              rw [hPost, show Integrated.node u (G.source e) = _ from hEq, hSentStep]; simpa using ih
            | work job =>
              rcases hPart with ⟨_, hEq⟩
              unfold portSearchPotential at ih ⊢
              rw [hPost, show Integrated.node u (G.source e) = _ from hEq, hSentStep]
              simp only [isSendMatch, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Integrated.receiveWork]
              by_cases hStop : (Integrated.node (r.stateAt k) (G.source e)).stopped = true
              · simp only [hStop, ↓reduceIte]; exact ih
              · simp only [hStop, Bool.false_eq_true, ↓reduceIte]
                have hEng : ∀ st : Integrated.LocalState Edge,
                    (Integrated.engageOrAck G root (G.source e) e' st).search = st.search := by
                  intro st; unfold Integrated.engageOrAck; split_ifs <;> rfl
                rw [hEng]
                cases job with
                | register _ =>
                  simp only [Integrated.perform]; exact ih
                | wake tag =>
                  simp only [Integrated.perform]
                  by_cases hW : tag = b.base ∧ parents (G.source e) = some e'
                  · simp only [hW, Integrated.activate]
                    by_cases hSt : (Integrated.node (r.stateAt k) (G.source e)).search.started = true
                    · simp only [hSt, ↓reduceIte]; exact ih
                    · have hStF : (Integrated.node (r.stateAt k) (G.source e)).search.started = false :=
                        Bool.eq_false_iff.mpr hSt
                      unfold DelayedSeed.activate DelayedSeed.project HybridBFS.advertise Block.limit
                      by_cases hEqBase : old (G.source e) = some b.base
                      · simp [hEqBase, hStF, posWidth] at ih ⊢; omega
                      · simp [hEqBase, hStF] at ih ⊢; omega
                  · simp only [hW, ↓reduceIte]; exact ih
                | search frame =>
                  simp only [Integrated.perform]
                  have hB := acceptSearch_port_search_budget (G := G) (b := b)
                    (G.source e) e' e frame (Integrated.node (r.stateAt k) (G.source e)).search
                  dsimp only at ih
                  change Integrated.sentOn e Integrated.isSearchFrame r k +
                      ((DelayedSeed.acceptSearch G (G.source e) b e' frame
                        (Integrated.node (r.stateAt k) (G.source e)).search).work.pending e).length +
                      HybridBFS.remaining b (DelayedSeed.acceptSearch G (G.source e) b e' frame
                        (Integrated.node (r.stateAt k) (G.source e)).search).work.distance +
                      (if (Integrated.node (r.stateAt k) (G.source e)).search.started = false ∧
                          old (G.source e) = some b.base ∧ 0 < b.width then 1 else 0) ≤ b.width
                  omega
  have hN := hMono n
  unfold portSearchPotential at hN
  dsimp only at hN
  omega

/-- Per-port registration send + pending + remaining-slot potential in `Integrated`. -/
private def portRegPotential (b : Block)
    (r : Path (Integrated.Config Node Edge) (Integrated.Act Node Edge))
    (e : Edge) (n : Nat) : Nat :=
  let st := Integrated.node (r.stateAt n) (G.source e)
  Integrated.sentOn e Integrated.isRegistrationFrame r n +
    (st.registrationPending e).length +
    HybridBFS.remaining b st.search.work.distance

/-- In any `Integrated` execution, at most `b.width` registration notices can ever be
sent or queued on any single directed port `e`. -/
theorem integrated_port_reg_budget
    (run : r.IsExecution (Integrated.network G root b old parents))
    (oldWithin : ∀ i d, old i = some d → d ≤ b.base) (e : Edge) (n : Nat) :
    Integrated.sentOn e Integrated.isRegistrationFrame r n +
      ((Integrated.node (r.stateAt n) (G.source e)).registrationPending e).length ≤ b.width := by
  have hMono : ∀ k, portRegPotential (G := G) b r e k ≤ b.width := by
    intro k
    induction k with
    | zero =>
      have hInit : Integrated.node (r.stateAt 0) (G.source e) =
          Integrated.makeInitial G old parents (G.source e) := run.1 (.inl (G.source e))
      unfold portRegPotential
      rw [hInit]
      change 0 + 0 + HybridBFS.remaining b (old (G.source e)) ≤ b.width
      cases hOld : old (G.source e) with
      | none => simp [HybridBFS.remaining]
      | some d =>
        have hLe := oldWithin (G.source e) d hOld
        simp only [HybridBFS.remaining]; omega
    | succ k ih =>
      cases hEv : r.events.get? k with
      | none =>
        have hSt : r.stateAt (k + 1) = r.stateAt k := by simp [Path.stateAt, hEv]
        unfold portRegPotential at ih ⊢
        simpa [hSt, Integrated.sentOn, Word.rank, hEv] using ih
      | some ev =>
        rcases ev with ⟨act, u⟩
        have hPost : r.stateAt (k + 1) = u := by simp [Path.stateAt, hEv]
        have hPart : Participates (Integrated.process G root b old parents (G.source e))
            (Integrated.node (r.stateAt k) (G.source e)) act (Integrated.node u (G.source e)) :=
          (run.2 k act u hEv).2 (.inl (G.source e))
        have hSentStep : Integrated.sentOn e Integrated.isRegistrationFrame r (k + 1) =
            Integrated.sentOn e Integrated.isRegistrationFrame r k +
              if isSendMatch e Integrated.isRegistrationFrame act then 1 else 0 := by
          unfold Integrated.sentOn
          rw [word_rank_succ, hEv]
          cases act with
          | send e' f =>
            by_cases hEq : e' = e <;> by_cases hF : Integrated.isRegistrationFrame f = true <;>
              simp [hEq, hF]
          | _ => simp
        unfold Participates at hPart
        split at hPart
        · next hAbs =>
          have hNotSend : isSendMatch e Integrated.isRegistrationFrame act = false := by
            cases act with
            | send e' f =>
              by_cases hEq : e' = e
              · subst hEq
                simp [Integrated.process, PointToPoint.role, PointToPoint.control] at hAbs
              · simp [hEq]
            | _ => rfl
          unfold portRegPotential at ih ⊢
          rw [hPost, show Integrated.node u (G.source e) = Integrated.node (r.stateAt k) (G.source e) from hPart,
            hSentStep, hNotSend]
          simpa using ih
        · cases act with
          | invoke _ x => exact x.elim
          | stop _ =>
            rcases hPart with ⟨_, hEq⟩
            unfold portRegPotential at ih ⊢
            rw [hPost, show Integrated.node u (G.source e) = _ from hEq, hSentStep]; simpa using ih
          | respond _ x =>
            cases x
            rcases hPart with ⟨_, _, _, _, _, _, hEq⟩
            unfold portRegPotential at ih ⊢
            rw [hPost, show Integrated.node u (G.source e) = _ from hEq, hSentStep]; simpa using ih
          | internal j c =>
            cases c with
            | begin =>
              rcases hPart with ⟨_, _, _, hNotSt, hEq⟩
              unfold portRegPotential at ih ⊢
              rw [hPost, show Integrated.node u (G.source e) = _ from hEq, hSentStep]
              simp only [isSendMatch, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
                Integrated.activate, hNotSt]
              have hDist : (DelayedSeed.activate G (G.source e) b
                  (decide (old (G.source e) = some b.base))
                  (Integrated.node (r.stateAt k) (G.source e)).search).work.distance =
                  (Integrated.node (r.stateAt k) (G.source e)).search.work.distance := by
                unfold DelayedSeed.activate DelayedSeed.project; split_ifs <;> rfl
              rw [hDist]; exact ih
            | release =>
              rcases hPart with ⟨_, _, _, _, _, _, hEq⟩
              unfold portRegPotential at ih ⊢
              rw [hPost, show Integrated.node u (G.source e) = _ from hEq, hSentStep]; simpa using ih
          | send e' f =>
            cases f with
            | acknowledgment =>
              rcases hPart with ⟨_, _, _, hEq⟩
              unfold portRegPotential at ih ⊢
              rw [hPost, show Integrated.node u (G.source e) = _ from hEq, hSentStep]
              simpa [Integrated.isRegistrationFrame] using ih
            | work job =>
              cases job with
              | wake _ =>
                rcases hPart with ⟨_, _, _, _, _, hEq⟩
                unfold portRegPotential at ih ⊢
                rw [hPost, show Integrated.node u (G.source e) = _ from hEq, hSentStep]
                simpa [Integrated.isRegistrationFrame] using ih
              | search _ =>
                rcases hPart with ⟨_, _, _, _, _, hEq⟩
                unfold portRegPotential at ih ⊢
                rw [hPost, show Integrated.node u (G.source e) = _ from hEq, hSentStep]
                simpa [Integrated.isRegistrationFrame] using ih
              | register flag =>
                rcases hPart with ⟨_, _, _, tail, hHd, hEq⟩
                unfold portRegPotential at ih ⊢
                rw [hPost, show Integrated.node u (G.source e) = _ from hEq, hSentStep]
                by_cases hEqE : e' = e
                · subst hEqE
                  simp only [isSendMatch, decide_true, Integrated.isRegistrationFrame, Bool.and_self,
                    ↓reduceIte, Function.update_self]
                  dsimp only at ih
                  rw [hHd, List.length_cons] at ih
                  omega
                · simp only [isSendMatch, hEqE, decide_false, Bool.false_and, Bool.false_eq_true,
                    ↓reduceIte, Nat.add_zero, Function.update_of_ne (Ne.symm hEqE)]
                  exact ih
          | receive e' f =>
            cases f with
            | acknowledgment =>
              rcases hPart with ⟨_, hEq⟩
              unfold portRegPotential at ih ⊢
              rw [hPost, show Integrated.node u (G.source e) = _ from hEq, hSentStep]; simpa using ih
            | work job =>
              rcases hPart with ⟨_, hEq⟩
              unfold portRegPotential at ih ⊢
              rw [hPost, show Integrated.node u (G.source e) = _ from hEq, hSentStep]
              simp only [isSendMatch, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Integrated.receiveWork]
              by_cases hStop : (Integrated.node (r.stateAt k) (G.source e)).stopped = true
              · simp only [hStop, ↓reduceIte]; exact ih
              · simp only [hStop, Bool.false_eq_true, ↓reduceIte]
                have hEng : ∀ st : Integrated.LocalState Edge,
                    (Integrated.engageOrAck G root (G.source e) e' st).registrationPending = st.registrationPending ∧
                    (Integrated.engageOrAck G root (G.source e) e' st).search = st.search := by
                  intro st; unfold Integrated.engageOrAck; split_ifs <;> exact ⟨rfl, rfl⟩
                rw [(hEng _).1, (hEng _).2]
                cases job with
                | register _ =>
                  simp only [Integrated.perform]; exact ih
                | wake tag =>
                  simp only [Integrated.perform]
                  by_cases hW : tag = b.base ∧ parents (G.source e) = some e'
                  · simp only [hW.1, hW.2, and_self, ↓reduceIte, Integrated.activate]
                    split_ifs
                    · exact ih
                    · have hDist : (DelayedSeed.activate G (G.source e) b
                          (decide (old (G.source e) = some b.base))
                          (Integrated.node (r.stateAt k) (G.source e)).search).work.distance =
                          (Integrated.node (r.stateAt k) (G.source e)).search.work.distance := by
                        unfold DelayedSeed.activate DelayedSeed.project; split_ifs <;> rfl
                      rw [hDist]; exact ih
                  · simp only [hW, ↓reduceIte]; exact ih
                | search frame =>
                  simp only [Integrated.perform]
                  have hB := acceptSearch_port_reg_budget (G := G) (b := b)
                    (G.source e) e' e frame (Integrated.node (r.stateAt k) (G.source e))
                  dsimp only at hB ih ⊢
                  omega
  have hN := hMono n
  unfold portRegPotential at hN
  dsimp only at hN
  omega

/-- For any node already in the old tree (`old i = some d`, `d ≤ b.base`), its distance never
changes in block `b`, so it sends and queues `0` registration notices on every port `e`,
and `0` search frames whenever `d < b.base` (and at most `1` search frame when `d = b.base`). -/
theorem integrated_old_node_work_bounds
    (run : r.IsExecution (Integrated.network G root b old parents))
    {e : Edge} {d : Nat} (hOld : old (G.source e) = some d) (hLe : d ≤ b.base) (n : Nat) :
    (Integrated.node (r.stateAt n) (G.source e)).search.work.distance = some d ∧
    Integrated.sentOn e Integrated.isRegistrationFrame r n +
      ((Integrated.node (r.stateAt n) (G.source e)).registrationPending e).length = 0 ∧
    Integrated.sentOn e Integrated.isSearchFrame r n +
      ((Integrated.node (r.stateAt n) (G.source e)).search.work.pending e).length +
      (if (Integrated.node (r.stateAt n) (G.source e)).search.started = false ∧ d = b.base ∧ 0 < b.width then 1 else 0) ≤
      (if d = b.base ∧ 0 < b.width then 1 else 0) := by
  induction n with
  | zero =>
    have hInit : Integrated.node (r.stateAt 0) (G.source e) =
        Integrated.makeInitial G old parents (G.source e) := run.1 (.inl (G.source e))
    rw [hInit]
    refine ⟨by simpa [Integrated.makeInitial] using hOld, rfl, ?_⟩
    change 0 + 0 + (if false = false ∧ d = b.base ∧ 0 < b.width then 1 else 0) ≤
      (if d = b.base ∧ 0 < b.width then 1 else 0)
    simp
  | succ k ih =>
    rcases ih with ⟨hDistK, hRegK, hSearchK⟩
    cases hEv : r.events.get? k with
    | none =>
      have hSt : r.stateAt (k + 1) = r.stateAt k := by simp [Path.stateAt, hEv]
      simpa [hSt, Integrated.sentOn, Word.rank, hEv] using And.intro hDistK (And.intro hRegK hSearchK)
    | some ev =>
      rcases ev with ⟨act, u⟩
      have hPost : r.stateAt (k + 1) = u := by simp [Path.stateAt, hEv]
      have hPart : Participates (Integrated.process G root b old parents (G.source e))
          (Integrated.node (r.stateAt k) (G.source e)) act (Integrated.node u (G.source e)) :=
        (run.2 k act u hEv).2 (.inl (G.source e))
      have hRegStep : Integrated.sentOn e Integrated.isRegistrationFrame r (k + 1) =
          Integrated.sentOn e Integrated.isRegistrationFrame r k +
            if isSendMatch e Integrated.isRegistrationFrame act then 1 else 0 := by
        unfold Integrated.sentOn; rw [word_rank_succ, hEv]
        cases act with
        | send e' f => by_cases h1 : e' = e <;> by_cases h2 : Integrated.isRegistrationFrame f = true <;> simp [h1, h2]
        | _ => simp
      have hSearchStep : Integrated.sentOn e Integrated.isSearchFrame r (k + 1) =
          Integrated.sentOn e Integrated.isSearchFrame r k +
            if isSendMatch e Integrated.isSearchFrame act then 1 else 0 := by
        unfold Integrated.sentOn; rw [word_rank_succ, hEv]
        cases act with
        | send e' f => by_cases h1 : e' = e <;> by_cases h2 : Integrated.isSearchFrame f = true <;> simp [h1, h2]
        | _ => simp
      unfold Participates at hPart
      split at hPart
      · next hAbs =>
        have hNotR : isSendMatch e Integrated.isRegistrationFrame act = false := by
          cases act with
          | send e' f =>
            by_cases hEq : e' = e
            · subst hEq; simp [Integrated.process, PointToPoint.role, PointToPoint.control] at hAbs
            · simp [hEq]
          | _ => rfl
        have hNotS : isSendMatch e Integrated.isSearchFrame act = false := by
          cases act with
          | send e' f =>
            by_cases hEq : e' = e
            · subst hEq; simp [Integrated.process, PointToPoint.role, PointToPoint.control] at hAbs
            · simp [hEq]
          | _ => rfl
        rw [hPost, show Integrated.node u (G.source e) = Integrated.node (r.stateAt k) (G.source e) from hPart,
          hRegStep, hSearchStep, hNotR, hNotS]
        simpa using And.intro hDistK (And.intro hRegK hSearchK)
      · cases act with
        | invoke _ x => exact x.elim
        | stop _ =>
          rcases hPart with ⟨_, hEq⟩
          rw [hPost, show Integrated.node u (G.source e) = _ from hEq, hRegStep, hSearchStep]
          simpa using And.intro hDistK (And.intro hRegK hSearchK)
        | respond _ x =>
          cases x; rcases hPart with ⟨_, _, _, _, _, _, hEq⟩
          rw [hPost, show Integrated.node u (G.source e) = _ from hEq, hRegStep, hSearchStep]
          simpa using And.intro hDistK (And.intro hRegK hSearchK)
        | internal j c =>
          cases c with
          | begin =>
            rcases hPart with ⟨_, _, _, hNotSt, hEq⟩
            rw [hPost, show Integrated.node u (G.source e) = _ from hEq, hRegStep, hSearchStep]
            simp only [isSendMatch, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
              Integrated.activate, hNotSt]
            unfold DelayedSeed.activate DelayedSeed.project HybridBFS.advertise Block.limit
            by_cases hEqB : d = b.base
            · subst hEqB
              by_cases hW : 0 < b.width
              · simp [hOld, hNotSt, hW, hDistK] at hSearchK ⊢
                exact ⟨by simpa using hRegK, by simp [hSearchK.1, hSearchK.2]⟩
              · simp [hOld, hNotSt, hW, hDistK] at hSearchK ⊢
                exact ⟨by simpa using hRegK, hSearchK⟩
            · simp [hOld, hEqB, hNotSt, hDistK] at hSearchK ⊢
              exact ⟨by simpa using hRegK, hSearchK⟩
          | release =>
            rcases hPart with ⟨_, _, _, _, _, _, hEq⟩
            rw [hPost, show Integrated.node u (G.source e) = _ from hEq, hRegStep, hSearchStep]
            simpa using And.intro hDistK (And.intro hRegK hSearchK)
        | send e' f =>
          cases f with
          | acknowledgment =>
            rcases hPart with ⟨_, _, _, hEq⟩
            rw [hPost, show Integrated.node u (G.source e) = _ from hEq, hRegStep, hSearchStep]
            simpa [Integrated.isRegistrationFrame, Integrated.isSearchFrame] using And.intro hDistK (And.intro hRegK hSearchK)
          | work job =>
            cases job with
            | wake _ =>
              rcases hPart with ⟨_, _, _, _, _, hEq⟩
              rw [hPost, show Integrated.node u (G.source e) = _ from hEq, hRegStep, hSearchStep]
              simpa [Integrated.isRegistrationFrame, Integrated.isSearchFrame] using And.intro hDistK (And.intro hRegK hSearchK)
            | search _ =>
              rcases hPart with ⟨_, _, _, tail, hHd, hEq⟩
              rw [hPost, show Integrated.node u (G.source e) = _ from hEq, hRegStep, hSearchStep]
              by_cases hEqE : e' = e
              · subst hEqE
                simp only [isSendMatch, decide_true, Integrated.isRegistrationFrame,
                  Integrated.isSearchFrame, Bool.and_false, Bool.and_self, Bool.false_eq_true,
                  ↓reduceIte, Nat.add_zero, Function.update_self]
                rw [hHd, List.length_cons] at hSearchK
                exact ⟨hDistK, hRegK, by omega⟩
              · simp only [isSendMatch, hEqE, decide_false, Bool.false_and, Bool.false_eq_true,
                  ↓reduceIte, Nat.add_zero, Function.update_of_ne (Ne.symm hEqE)]
                exact ⟨hDistK, hRegK, hSearchK⟩
            | register _ =>
              rcases hPart with ⟨_, _, _, tail, hHd, hEq⟩
              rw [hPost, show Integrated.node u (G.source e) = _ from hEq, hRegStep, hSearchStep]
              by_cases hEqE : e' = e
              · subst hEqE
                rw [hHd, List.length_cons] at hRegK; omega
              · simp only [isSendMatch, hEqE, decide_false, Bool.false_and, Bool.false_eq_true,
                  ↓reduceIte, Nat.add_zero, Function.update_of_ne (Ne.symm hEqE)]
                exact ⟨hDistK, hRegK, hSearchK⟩
        | receive e' f =>
          cases f with
          | acknowledgment =>
            rcases hPart with ⟨_, hEq⟩
            rw [hPost, show Integrated.node u (G.source e) = _ from hEq, hRegStep, hSearchStep]
            simpa using And.intro hDistK (And.intro hRegK hSearchK)
          | work job =>
            rcases hPart with ⟨_, hEq⟩
            rw [hPost, show Integrated.node u (G.source e) = _ from hEq, hRegStep, hSearchStep]
            simp only [isSendMatch, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Integrated.receiveWork]
            by_cases hStop : (Integrated.node (r.stateAt k) (G.source e)).stopped = true
            · simp only [hStop, ↓reduceIte]; exact ⟨hDistK, hRegK, hSearchK⟩
            · simp only [hStop, Bool.false_eq_true, ↓reduceIte]
              have hEng : ∀ st : Integrated.LocalState Edge,
                  (Integrated.engageOrAck G root (G.source e) e' st).search = st.search ∧
                  (Integrated.engageOrAck G root (G.source e) e' st).registrationPending = st.registrationPending := by
                intro st; unfold Integrated.engageOrAck; split_ifs <;> exact ⟨rfl, rfl⟩
              rw [(hEng _).1, (hEng _).2]
              cases job with
              | register _ =>
                simp only [Integrated.perform]; exact ⟨hDistK, hRegK, hSearchK⟩
              | search frame =>
                simp only [Integrated.perform]
                have hNoChg := acceptSearch_preserves_old_distance (G := G) (b := b)
                  (G.source e) e' frame (Integrated.node (r.stateAt k) (G.source e)).search hDistK hLe
                simp only [hNoChg, Registration.changeParent, ne_eq, not_true_eq_false, and_false, ↓reduceIte]
                exact ⟨hDistK, hRegK, hSearchK⟩
              | wake tag =>
                simp only [Integrated.perform]
                by_cases hW : tag = b.base ∧ parents (G.source e) = some e'
                · simp only [hW.1, hW.2, and_self, ↓reduceIte, Integrated.activate]
                  by_cases hSt : (Integrated.node (r.stateAt k) (G.source e)).search.started = true
                  · simp only [hSt, ↓reduceIte] at hSearchK ⊢; exact ⟨hDistK, hRegK, hSearchK⟩
                  · have hStF : (Integrated.node (r.stateAt k) (G.source e)).search.started = false :=
                      Bool.eq_false_iff.mpr hSt
                    unfold DelayedSeed.activate DelayedSeed.project HybridBFS.advertise Block.limit
                    by_cases hEqB : d = b.base
                    · subst hEqB
                      by_cases hW0 : 0 < b.width
                      · simp [hOld, hStF, hW0, hDistK] at hSearchK ⊢
                        exact ⟨by simpa using hRegK, by simp [hSearchK.1, hSearchK.2]⟩
                      · simp [hOld, hStF, hW0, hDistK] at hSearchK ⊢
                        exact ⟨by simpa using hRegK, hSearchK⟩
                    · simp [hOld, hEqB, hStF, hDistK] at hSearchK ⊢
                      exact ⟨by simpa using hRegK, hSearchK⟩
                · simp only [hW, ↓reduceIte]; exact ⟨hDistK, hRegK, hSearchK⟩

/-- Tight per-port work-send + pending-buffer bound in `Integrated`:
`sentOn e isWork + wakePending + searchPending + regPending ≤ 2 * b.width + 1`. -/
theorem integrated_port_work_sends_and_pending_le
    (run : r.IsExecution (Integrated.network G root b old parents))
    (oldWithin : ∀ i d, old i = some d → d ≤ b.base)
    (posWidth : 0 < b.width) (e : Edge) (n : Nat) :
    let st := Integrated.node (r.stateAt n) (G.source e)
    Integrated.sentOn e Integrated.isWork r n +
      (if st.wakePending e = true then 1 else 0) +
      (st.search.work.pending e).length +
      (st.registrationPending e).length ≤ 2 * b.width + 1 := by
  dsimp only
  rw [Integrated.work_sends_by_kind]
  have hS := integrated_port_search_budget run oldWithin posWidth e n
  have hR := integrated_port_reg_budget run oldWithin e n
  have hW := Integrated.actual_wake_cost run e n
  unfold Integrated.wakeBudget at hW
  omega

/-- Tight per-port work-send + pending-buffer bound for an internal old-tree node
(`old (G.source e) = some d`, `d < b.base`): at most `1` total. -/
theorem integrated_port_work_sends_and_pending_old_lt_le_one
    (run : r.IsExecution (Integrated.network G root b old parents))
    {e : Edge} {d : Nat} (hOld : old (G.source e) = some d) (hLt : d < b.base) (n : Nat) :
    let st := Integrated.node (r.stateAt n) (G.source e)
    Integrated.sentOn e Integrated.isWork r n +
      (if st.wakePending e = true then 1 else 0) +
      (st.search.work.pending e).length +
      (st.registrationPending e).length ≤ 1 := by
  dsimp only
  rw [Integrated.work_sends_by_kind]
  have ⟨_, hR, hS⟩ := integrated_old_node_work_bounds run hOld hLt.le n
  have hW := Integrated.actual_wake_cost run e n
  unfold Integrated.wakeBudget at hW
  have hNe : ¬ (d = b.base ∧ 0 < b.width) := fun h => by omega
  simp only [hNe, and_false, ↓reduceIte] at hS
  omega

/-- Tight per-port ack-send + pending-acks bound in `Integrated` (independent of `|E|`!):
`sentOn e isAck + acks e ≤ 2 * b.width + 1`. -/
theorem integrated_port_ack_sends_and_pending_le
    (run : r.IsExecution (Integrated.network G root b old parents)) (live : Integrated.NoStops r)
    (oldWithin : ∀ i d, old i = some d → d ≤ b.base)
    (posWidth : 0 < b.width) (e : Edge) (n : Nat) :
    Integrated.sentOn e Integrated.isAck r n +
      (Integrated.node (r.stateAt n) (G.source e)).acks e ≤ 2 * b.width + 1 := by
  have hCred := (Integrated.actual_credits run live n).balanced (G.reverse e)
  have hOut := Integrated.outstanding_traffic_balance run live (G.reverse e) n
  have hChan := Integrated.channel_traffic_balance run e Integrated.isAck n
  have hWork := integrated_port_work_sends_and_pending_le run oldWithin posWidth (G.reverse e) n
  rw [G.reverse_reverse] at hOut
  unfold Integrated.credit at hCred
  rw [G.target_reverse, G.reverse_reverse] at hCred
  omega

/-- Tight per-port physical FIFO occupancy bound in `Integrated` (independent of `|E|`!):
at most `4 * b.width + 2` frames in transit on any single directed port `e`. -/
theorem integrated_port_transit_length_le
    (run : r.IsExecution (Integrated.network G root b old parents)) (live : Integrated.NoStops r)
    (oldWithin : ∀ i d, old i = some d → d ≤ b.base)
    (posWidth : 0 < b.width) (e : Edge) (n : Nat) :
    (Integrated.transit (r.stateAt n) e).length ≤ 4 * b.width + 2 := by
  have hSplit : ∀ l : List Integrated.Frame,
      l.length = l.countP Integrated.isWork + l.countP Integrated.isAck := by
    intro l; induction l with
    | nil => simp
    | cons hd tl ih =>
      cases hd with
      | work _ => simp only [List.length_cons, List.countP_cons, Integrated.isWork, Integrated.isAck, ↓reduceIte, Bool.false_eq_true, ih]; omega
      | acknowledgment => simp only [List.length_cons, List.countP_cons, Integrated.isWork, Integrated.isAck, ↓reduceIte, Bool.false_eq_true, ih]; omega
  rw [hSplit]
  have hBW := Integrated.channel_traffic_balance run e Integrated.isWork n
  have hBA := Integrated.channel_traffic_balance run e Integrated.isAck n
  have hW := integrated_port_work_sends_and_pending_le run oldWithin posWidth e n
  have hA := integrated_port_ack_sends_and_pending_le run live oldWithin posWidth e n
  omega

end IntegratedPortBounds

section EpochPortDeadlines

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge] [Countable Node] [Countable Edge]
variable {G : Wiring Node Edge} {root : Node} {width epoch : Nat}
variable {old : Node → Option Nat} {parents : Node → Option Edge}
variable {r : Path (Config Node Edge) (Act Node Edge)}
variable {bound : (tasks G root width).Task → Option Duration} {time : Nat → ℝ≥0}

/-- Number of `.work` sends on port `e` in the relative prefix `[first, first + k)`. -/
def epochWorkSendsOn (r : Path (Config Node Edge) (Act Node Edge)) (first : Nat) (e : Edge) (k : Nat) : Nat :=
  Word.rank (fun j => (r.events.get? (first + j)).elim false (fun ev =>
    match ev.1 with
    | .send e' p => decide (e' = e) && match p.payload with | .work _ => true | _ => false
    | _ => false)) k

/-- Number of `.ack` sends on port `e` in the relative prefix `[first, first + k)`. -/
def epochAckSendsOn (r : Path (Config Node Edge) (Act Node Edge)) (first : Nat) (e : Edge) (k : Nat) : Nat :=
  Word.rank (fun j => (r.events.get? (first + j)).elim false (fun ev =>
    match ev.1 with
    | .send e' p => decide (e' = e) && match p.payload with | .ack _ => true | _ => false
    | _ => false)) k

/-- Total queued work items on port `e` at `s`. -/
def workBufferLen (s : Local Edge) (e : Edge) : Nat :=
  (if s.core.wakePending e = true then 1 else 0) +
    (s.core.search.work.pending e).length +
    (s.core.registrationPending e).length

omit [DecidableEq Node] [DecidableEq Edge] [Countable Node] [Countable Edge] in
private lemma workBufferLen_eq_zero_iff (s : Local Edge) (e : Edge) :
    workBufferLen s e = 0 ↔
      s.core.wakePending e = false ∧
      s.core.search.work.pending e = [] ∧
      s.core.registrationPending e = [] := by
  unfold workBufferLen
  cases hW : s.core.wakePending e <;>
    cases hS : s.core.search.work.pending e <;>
    cases hR : s.core.registrationPending e <;>
    simp

omit [Countable Node] [Countable Edge] in
/-- Per-port work-send + buffer, ack-send + buffer, and FIFO length bounds lifted to any
validated `PhaseWindow`. -/
theorem epoch_port_traffic_bounds {first length : Nat}
    (run : r.IsExecution (network G root width)) (noStops : NoStops r)
    (start : InBlock G root epoch old parents (r.stateAt first))
    (window : PhaseWindow r root epoch first length)
    (init : (Integrated.network G root (blockAt width epoch) old parents).initial
      (blockConfig epoch (r.stateAt first)))
    (oldWithin : ∀ i d, old i = some d → d ≤ (blockAt width epoch).base)
    (posWidth : 0 < width) (e : Edge) :
    (∀ k ≤ length, epochWorkSendsOn r first e k + workBufferLen (node (r.stateAt (first + k)) (G.source e)) e ≤ 2 * width + 1) ∧
    (∀ d, old (G.source e) = some d → d < (blockAt width epoch).base →
      ∀ k ≤ length, epochWorkSendsOn r first e k + workBufferLen (node (r.stateAt (first + k)) (G.source e)) e ≤ 1) ∧
    (∀ k ≤ length, epochAckSendsOn r first e k + (node (r.stateAt (first + k)) (G.source e)).core.acks e ≤ 2 * width + 1) ∧
    (∀ k ≤ length, (transit (r.stateAt (first + k)) e).length ≤ 4 * width + 2) := by
  obtain ⟨path, pathRun, pathNoStops, pathStates, pathEvents⟩ :=
    actual_phase_execution run noStops start window init
  have hInBlock := actual_phase_interval run noStops start window
  have hWorkEq : ∀ k ≤ length, epochWorkSendsOn r first e k = Integrated.sentOn e Integrated.isWork path k := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k' ih =>
      unfold epochWorkSendsOn Integrated.sentOn at ih ⊢
      rw [word_rank_succ, word_rank_succ, ih (Nat.le_of_succ_le hk), pathEvents k']
      simp only [Nat.lt_of_succ_le hk, ↓reduceIte]
      cases hEv : r.events.get? (first + k') with
      | none => simp
      | some ev =>
        rcases ev with ⟨a, u⟩
        simp only [Option.bind_some, Option.elim_some, phaseEvent]
        cases a with
        | send e' p =>
          cases hP : p.payload <;>
            by_cases hEq : e' = e <;>
            simp [blockAction, blockFrame, Integrated.isWork, hEq, hP]
        | receive e' p =>
          cases hP : p.payload <;> simp [blockAction, blockFrame, hP]
        | internal i c =>
          cases c <;> simp [blockAction]
        | respond _ _ | stop _ => simp [blockAction]
        | invoke _ x => exact x.elim
  have hAckEq : ∀ k ≤ length, epochAckSendsOn r first e k = Integrated.sentOn e Integrated.isAck path k := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k' ih =>
      unfold epochAckSendsOn Integrated.sentOn at ih ⊢
      rw [word_rank_succ, word_rank_succ, ih (Nat.le_of_succ_le hk), pathEvents k']
      simp only [Nat.lt_of_succ_le hk, ↓reduceIte]
      cases hEv : r.events.get? (first + k') with
      | none => simp
      | some ev =>
        rcases ev with ⟨a, u⟩
        simp only [Option.bind_some, Option.elim_some, phaseEvent]
        cases a with
        | send e' p =>
          cases hP : p.payload <;>
            by_cases hEq : e' = e <;>
            simp [blockAction, blockFrame, Integrated.isAck, hEq, hP]
        | receive e' p =>
          cases hP : p.payload <;> simp [blockAction, blockFrame, hP]
        | internal i c =>
          cases c <;> simp [blockAction]
        | respond _ _ | stop _ => simp [blockAction]
        | invoke _ x => exact x.elim
  have hBufEq : ∀ k ≤ length, workBufferLen (node (r.stateAt (first + k)) (G.source e)) e =
      (if (Integrated.node (path.stateAt k) (G.source e)).wakePending e = true then 1 else 0) +
      ((Integrated.node (path.stateAt k) (G.source e)).search.work.pending e).length +
      ((Integrated.node (path.stateAt k) (G.source e)).registrationPending e).length := by
    intro k hk
    rw [pathStates k hk]
    have hDorm := (hInBlock k hk).dormant (G.source e)
    unfold workBufferLen Integrated.node blockConfig phaseView
    by_cases hLt : (node (r.stateAt (first + k)) (G.source e)).epoch < epoch
    · have hDr := (hDorm hLt).2.1 e rfl
      simp [hLt, reset, hDr.1, hDr.2.1, hDr.2.2.1]
    · simp [hLt]
  have hAckBufEq : ∀ k ≤ length, (node (r.stateAt (first + k)) (G.source e)).core.acks e =
      (Integrated.node (path.stateAt k) (G.source e)).acks e := by
    intro k hk
    rw [pathStates k hk]
    have hDorm := (hInBlock k hk).dormant (G.source e)
    unfold Integrated.node blockConfig phaseView
    by_cases hLt : (node (r.stateAt (first + k)) (G.source e)).epoch < epoch
    · have hDr := (hDorm hLt).2.2 e rfl
      simp [hLt, reset, hDr]
    · simp [hLt]
  refine ⟨fun k hk => ?_, fun d hOld hLt k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · rw [hWorkEq k hk, hBufEq k hk]
    have h := integrated_port_work_sends_and_pending_le pathRun oldWithin posWidth e k
    dsimp only [blockAt] at h; omega
  · rw [hWorkEq k hk, hBufEq k hk]
    have h := integrated_port_work_sends_and_pending_old_lt_le_one pathRun hOld hLt k
    dsimp only at h; omega
  · rw [hAckEq k hk, hAckBufEq k hk]
    exact integrated_port_ack_sends_and_pending_le pathRun pathNoStops oldWithin posWidth e k
  · have hLen : (transit (r.stateAt (first + k)) e).length =
        (Integrated.transit (path.stateAt k) e).length := by
      rw [pathStates k hk]
      change (transit (r.stateAt (first + k)) e).length =
        ((transit (r.stateAt (first + k)) e).filterMap (fun p => blockFrame p.payload)).length
      have hTag := (hInBlock k hk).tagged e
      generalize hLs : transit (r.stateAt (first + k)) e = ls at hTag ⊢
      clear hLs
      induction ls with
      | nil => simp
      | cons hd tl ih =>
        have hNe : hd.payload ≠ .finish := (hTag hd (List.mem_cons_self ..)).2
        have hSub : ∀ p ∈ tl, p.epoch = epoch ∧ p.payload ≠ .finish :=
          fun p hp => hTag p (List.mem_cons_of_mem _ hp)
        cases hP : hd.payload with
        | finish => exact (hNe hP).elim
        | work job => simp [blockFrame, hP, ih hSub]
        | ack flag => simp [blockFrame, hP, ih hSub]
    rw [hLen]
    exact integrated_port_transit_length_le pathRun pathNoStops oldWithin posWidth e k

private lemma work_task_enabled_of_buffer_pos {first length k : Nat}
    (run : r.IsExecution (network G root width)) (noStops : NoStops r)
    (start : InBlock G root epoch old parents (r.stateAt first))
    (window : PhaseWindow r root epoch first length)
    (init : (Integrated.network G root (blockAt width epoch) old parents).initial
      (blockConfig epoch (r.stateAt first)))
    (hk : k ≤ length) (e : Edge)
    (hPos : 0 < workBufferLen (node (r.stateAt (first + k)) (G.source e)) e) :
    (tasks G root width).Enabled ⟨.inl (G.source e), .inl ⟨e, rfl⟩⟩ (r.stateAt (first + k)) := by
  obtain ⟨path, pathRun, pathNoStops, pathStates, _⟩ :=
    actual_phase_execution run noStops start window init
  have hInBlock := actual_phase_interval run noStops start window k hk
  have hCred := Integrated.actual_credits pathRun pathNoStops k
  have hEpEq : (node (r.stateAt (first + k)) (G.source e)).epoch = epoch := by
    by_contra hNe
    have hLt : (node (r.stateAt (first + k)) (G.source e)).epoch < epoch :=
      lt_of_le_of_ne (hInBlock.epochBound _) hNe
    have hDr := (hInBlock.dormant _ hLt).2.1 e rfl
    have hZero : workBufferLen (node (r.stateAt (first + k)) (G.source e)) e = 0 :=
      (workBufferLen_eq_zero_iff _ _).mpr ⟨hDr.1, hDr.2.1, hDr.2.2.1⟩
    omega
  have hCoreEq : Integrated.node (path.stateAt k) (G.source e) =
      (node (r.stateAt (first + k)) (G.source e)).core := by
    rw [pathStates k hk]; simp [Integrated.node, blockConfig, phaseView, hEpEq]
  have hDisj : (node (r.stateAt (first + k)) (G.source e)).core.wakePending e = true ∨
      (node (r.stateAt (first + k)) (G.source e)).core.search.work.pending e ≠ [] ∨
      (node (r.stateAt (first + k)) (G.source e)).core.registrationPending e ≠ [] := by
    by_contra hNone; push Not at hNone
    have hZ := (workBufferLen_eq_zero_iff _ _).mpr ⟨Bool.eq_false_iff.mpr hNone.1, hNone.2.1, hNone.2.2⟩
    omega
  have hOwns : G.source e = root ∨ (node (r.stateAt (first + k)) (G.source e)).core.engagedVia.isSome := by
    have hO := hCred.pendingOwned e (by rw [hCoreEq]; exact hDisj)
    rw [hCoreEq] at hO; exact hO
  have hRun := hInBlock.running (G.source e)
  have hUnfin := hInBlock.unfinished (G.source e)
  have hMk : ∀ (job : Integrated.Job) (nextCore : Integrated.LocalState Edge),
      inner G root width (G.source e) (node (r.stateAt (first + k)) (G.source e))
        (.send e (.work job)) nextCore →
      (tasks G root width).Enabled ⟨.inl (G.source e), .inl ⟨e, rfl⟩⟩ (r.stateAt (first + k)) := by
    intro job nextCore hIn
    let family := PointToPoint.localTasks (endpoints G root width) (processTasks G root width)
    let localTask : Task G (G.source e) := .inl ⟨e, rfl⟩
    exact (family_task_enabled_iff (PointToPoint.compatible (endpoints G root width)) family
      (r.stateAt (first + k)) (.inl (G.source e)) localTask).mpr
      ⟨.send e ⟨epoch, .work job⟩, {node (r.stateAt (first + k)) (G.source e) with core := nextCore},
        by simp [family, PointToPoint.localTasks, processTasks, taskOf, localTask], ⟨rfl, hEpEq.symm, hUnfin, nextCore, hIn, rfl⟩⟩
  rcases hDisj with hWake | hSearch | hReg
  · exact hMk (.wake (blockAt width epoch).base) _
      ⟨rfl, hRun, hOwns, hWake, by rw [hEpEq], rfl⟩
  · obtain ⟨fr, tl, hEq⟩ := List.exists_cons_of_ne_nil hSearch
    exact hMk (.search fr) _ ⟨rfl, hRun, hOwns, tl, hEq, rfl⟩
  · obtain ⟨fl, tl, hEq⟩ := List.exists_cons_of_ne_nil hReg
    exact hMk (.register fl) _ ⟨rfl, hRun, hOwns, tl, hEq, rfl⟩

/-- Single-port `.work` drain deadline in a validated `PhaseWindow`:
from any `k ≤ length`, within `(cap - epochWorkSendsOn r first e k) * ell`, either the window
reaches `first + length` or all three work buffers on `e` are completely empty! -/
theorem epoch_work_port_empty_by {first length k cap : Nat}
    (run : r.IsExecution (network G root width)) (noStops : NoStops r)
    (clock : r.Admissible (tasks G root width) bound time)
    (start : InBlock G root epoch old parents (r.stateAt first))
    (window : PhaseWindow r root epoch first length)
    (init : (Integrated.network G root (blockAt width epoch) old parents).initial
      (blockConfig epoch (r.stateAt first)))
    (hk : k ≤ length) (e : Edge)
    (hCapBound : ∀ m ≤ length, epochWorkSendsOn r first e m +
      workBufferLen (node (r.stateAt (first + m)) (G.source e)) e ≤ cap)
    {ell : ℝ≥0} (workCap : ∃ b, bound ⟨.inl (G.source e), .inl ⟨e, rfl⟩⟩ = some b ∧ b.val ≤ ell) :
    ∃ m, k ≤ m ∧ m ≤ length ∧
      time (first + m) ≤ time (first + k) + ((cap - epochWorkSendsOn r first e k : Nat) : ℝ≥0) * ell ∧
      (m = length ∨ workBufferLen (node (r.stateAt (first + m)) (G.source e)) e = 0) := by
  obtain ⟨bDur, hbEq, hbLe⟩ := workCap
  let c : (tasks G root width).Task := ⟨.inl (G.source e), .inl ⟨e, rfl⟩⟩
  have hDrain : ∀ rem (k0 : Nat), k0 ≤ length →
      cap - epochWorkSendsOn r first e k0 ≤ rem →
      ∃ m, k0 ≤ m ∧ m ≤ length ∧
        time (first + m) ≤ time (first + k0) + (rem : ℝ≥0) * ell ∧
        (m = length ∨ workBufferLen (node (r.stateAt (first + m)) (G.source e)) e = 0) := by
    intro rem
    induction rem with
    | zero =>
      intro k0 hk0 hRem0
      have hB := hCapBound k0 hk0
      exact ⟨k0, le_rfl, hk0, by simp, Or.inr (by omega)⟩
    | succ rem' ih =>
      intro k0 hk0 hRem
      by_cases hEqLen : k0 = length
      · exact ⟨k0, le_rfl, hk0, le_add_of_nonneg_right (by positivity), Or.inl hEqLen⟩
      by_cases hZero : workBufferLen (node (r.stateAt (first + k0)) (G.source e)) e = 0
      · exact ⟨k0, le_rfl, hk0, le_add_of_nonneg_right (by positivity), Or.inr hZero⟩
      have hEn : (tasks G root width).Enabled c (r.stateAt (first + k0)) :=
        work_task_enabled_of_buffer_pos run noStops start window init hk0 e (Nat.pos_of_ne_zero hZero)
      obtain ⟨j, hge, ⟨act, u, hEvJ, hMemC | hDis⟩, hTimeJ⟩ := clock.wait c (first + k0) bDur hbEq hEn
      have hTimeEll : time (j + 1) ≤ time (first + k0) + ell :=
        hTimeJ.trans (add_le_add le_rfl hbLe)
      by_cases hOut : first + length ≤ j + 1
      · refine ⟨length, hk0, le_rfl, ?_, Or.inl rfl⟩
        calc time (first + length) ≤ time (j + 1) := clock.mono hOut
          _ ≤ time (first + k0) + ell := hTimeEll
          _ ≤ time (first + k0) + ((rem' + 1 : Nat) : ℝ≥0) * ell := by
            apply add_le_add le_rfl
            have h1 : (1 : ℝ≥0) ≤ ((rem' + 1 : Nat) : ℝ≥0) := by exact_mod_cast Nat.succ_pos rem'
            simpa using mul_le_mul_of_nonneg_right h1 (zero_le : (0 : ℝ≥0) ≤ ell)
      · push Not at hOut
        let k1 := j + 1 - first
        have hk1Eq : first + k1 = j + 1 := by omega
        have hk1Le : k1 ≤ length := by omega
        · have hSendWork : epochWorkSendsOn r first e k0 + 1 ≤ epochWorkSendsOn r first e k1 := by
            have hMono : epochWorkSendsOn r first e k0 ≤ epochWorkSendsOn r first e (j - first) := by
              unfold epochWorkSendsOn; exact word_rank_mono _ (by omega)
            have hStep : epochWorkSendsOn r first e k1 = epochWorkSendsOn r first e (j - first) + 1 := by
              have hIdx : k1 = (j - first) + 1 := by omega
              rw [hIdx]; unfold epochWorkSendsOn; rw [word_rank_succ]
              have hAdd : first + (j - first) = j := by omega
              rw [hAdd, hEvJ]
              change taskOf G (G.source e) act = some (.inl ⟨e, rfl⟩) at hMemC
              cases act with
              | send e' p =>
                simp only [taskOf] at hMemC
                split_ifs at hMemC with hOwn
                cases hP : p.payload with
                | work _ =>
                  rw [hP] at hMemC
                  have hEqE : e' = e := by simpa using hMemC
                  simp [hEqE, hP]
                | ack _ | finish => rw [hP] at hMemC; simp at hMemC
              | internal _ _ | respond _ _ | receive _ _ | stop _ => simp [taskOf] at hMemC
              | invoke _ x => exact x.elim
            omega
          have hRem1 : cap - epochWorkSendsOn r first e k1 ≤ rem' := by
            have hB := hCapBound k0 hk0; omega
          obtain ⟨m, hk1m, hmLe, hTimeM, hResM⟩ := ih k1 hk1Le hRem1
          refine ⟨m, by omega, hmLe, ?_, hResM⟩
          calc time (first + m) ≤ time (first + k1) + (rem' : ℝ≥0) * ell := hTimeM
            _ = time (j + 1) + (rem' : ℝ≥0) * ell := by rw [hk1Eq]
            _ ≤ (time (first + k0) + ell) + (rem' : ℝ≥0) * ell := add_le_add hTimeEll le_rfl
            _ = time (first + k0) + ((rem' + 1 : Nat) : ℝ≥0) * ell := by
              push_cast; ring
      · by_cases hOut : first + length ≤ j + 1
        · refine ⟨length, hk0, le_rfl, ?_, Or.inl rfl⟩
          calc time (first + length) ≤ time (j + 1) := clock.mono hOut
            _ ≤ time (first + k0) + ell := hTimeJ.trans (add_le_add le_rfl hbLe)
            _ ≤ time (first + k0) + ((rem' + 1 : Nat) : ℝ≥0) * ell := by
              apply add_le_add le_rfl
              have h1 : (1 : ℝ≥0) ≤ ((rem' + 1 : Nat) : ℝ≥0) := by exact_mod_cast Nat.succ_pos rem'
              simpa using mul_le_mul_of_nonneg_right h1 (zero_le : (0 : ℝ≥0) ≤ ell)
        · push Not at hOut
          let k1 := j + 1 - first
          have hk1Eq : first + k1 = j + 1 := by omega
          have hk1Le : k1 ≤ length := by omega
          rw [← Path.poststate hEvJ] at hDis
          have hZero1 : workBufferLen (node (r.stateAt (first + k1)) (G.source e)) e = 0 := by
            by_contra hNe
            exact hDis (hk1Eq ▸ work_task_enabled_of_buffer_pos run noStops start window init hk1Le e (Nat.pos_of_ne_zero hNe))
          refine ⟨k1, by omega, hk1Le, ?_, Or.inr hZero1⟩
          calc time (first + k1) = time (j + 1) := by rw [hk1Eq]
            _ ≤ time (first + k0) + ell := hTimeJ.trans (add_le_add le_rfl hbLe)
            _ ≤ time (first + k0) + ((rem' + 1 : Nat) : ℝ≥0) * ell := by
              apply add_le_add le_rfl
              have h1 : (1 : ℝ≥0) ≤ ((rem' + 1 : Nat) : ℝ≥0) := by exact_mod_cast Nat.succ_pos rem'
              simpa using mul_le_mul_of_nonneg_right h1 (zero_le : (0 : ℝ≥0) ≤ ell)
  exact hDrain (cap - epochWorkSendsOn r first e k) k hk le_rfl

private lemma ack_task_enabled_of_acks_pos {first length k : Nat}
    (run : r.IsExecution (network G root width)) (noStops : NoStops r)
    (start : InBlock G root epoch old parents (r.stateAt first))
    (window : PhaseWindow r root epoch first length)
    (hk : k ≤ length) (e : Edge)
    (hPos : 0 < (node (r.stateAt (first + k)) (G.source e)).core.acks e) :
    (tasks G root width).Enabled ⟨.inl (G.source e), .inr (.inl ⟨e, rfl⟩)⟩ (r.stateAt (first + k)) := by
  have hInBlock := actual_phase_interval run noStops start window k hk
  let s := r.stateAt (first + k)
  let i := G.source e
  let ep := (node s i).epoch
  let fl := (node s i).found
  let nextCore : Integrated.LocalState Edge :=
    {(node s i).core with acks := Function.update (node s i).core.acks e ((node s i).core.acks e - 1)}
  let family := PointToPoint.localTasks (endpoints G root width) (processTasks G root width)
  let localTask : Task G i := .inr (.inl ⟨e, rfl⟩)
  exact (family_task_enabled_iff (PointToPoint.compatible (endpoints G root width)) family
    s (.inl i) localTask).mpr
    ⟨.send e ⟨ep, .ack fl⟩, {node s i with core := nextCore},
      by simp [family, PointToPoint.localTasks, processTasks, taskOf, localTask, i],
      ⟨rfl, rfl, hInBlock.unfinished i, rfl, nextCore, ⟨rfl, hInBlock.running i, hPos, rfl⟩, rfl⟩⟩

/-- Single-port `.ack` drain deadline in a validated `PhaseWindow`:
from any `k ≤ length`, within `(cap - epochAckSendsOn r first e k) * ell`, either the window
reaches `first + length` or `acks e = 0`. -/
theorem epoch_ack_port_empty_by {first length k cap : Nat}
    (run : r.IsExecution (network G root width)) (noStops : NoStops r)
    (clock : r.Admissible (tasks G root width) bound time)
    (start : InBlock G root epoch old parents (r.stateAt first))
    (window : PhaseWindow r root epoch first length)
    (hk : k ≤ length) (e : Edge)
    (hCapBound : ∀ m ≤ length, epochAckSendsOn r first e m +
      (node (r.stateAt (first + m)) (G.source e)).core.acks e ≤ cap)
    {ell : ℝ≥0} (ackCap : ∃ b, bound ⟨.inl (G.source e), .inr (.inl ⟨e, rfl⟩)⟩ = some b ∧ b.val ≤ ell) :
    ∃ m, k ≤ m ∧ m ≤ length ∧
      time (first + m) ≤ time (first + k) + ((cap - epochAckSendsOn r first e k : Nat) : ℝ≥0) * ell ∧
      (m = length ∨ (node (r.stateAt (first + m)) (G.source e)).core.acks e = 0) := by
  obtain ⟨bDur, hbEq, hbLe⟩ := ackCap
  let c : (tasks G root width).Task := ⟨.inl (G.source e), .inr (.inl ⟨e, rfl⟩)⟩
  have hDrain : ∀ rem (k0 : Nat), k0 ≤ length →
      cap - epochAckSendsOn r first e k0 ≤ rem →
      ∃ m, k0 ≤ m ∧ m ≤ length ∧
        time (first + m) ≤ time (first + k0) + (rem : ℝ≥0) * ell ∧
        (m = length ∨ (node (r.stateAt (first + m)) (G.source e)).core.acks e = 0) := by
    intro rem
    induction rem with
    | zero =>
      intro k0 hk0 hRem0
      have hB := hCapBound k0 hk0
      exact ⟨k0, le_rfl, hk0, by simp, Or.inr (by omega)⟩
    | succ rem' ih =>
      intro k0 hk0 hRem
      by_cases hEqLen : k0 = length
      · exact ⟨k0, le_rfl, hk0, le_add_of_nonneg_right (by positivity), Or.inl hEqLen⟩
      by_cases hZero : (node (r.stateAt (first + k0)) (G.source e)).core.acks e = 0
      · exact ⟨k0, le_rfl, hk0, le_add_of_nonneg_right (by positivity), Or.inr hZero⟩
      have hEn : (tasks G root width).Enabled c (r.stateAt (first + k0)) :=
        ack_task_enabled_of_acks_pos run noStops start window hk0 e (Nat.pos_of_ne_zero hZero)
      obtain ⟨j, hge, ⟨act, u, hEvJ, hMemC | hDis⟩, hTimeJ⟩ := clock.wait c (first + k0) bDur hbEq hEn
      · have hTimeEll : time (j + 1) ≤ time (first + k0) + ell :=
          hTimeJ.trans (add_le_add le_rfl hbLe)
        by_cases hOut : first + length ≤ j + 1
        · refine ⟨length, hk0, le_rfl, ?_, Or.inl rfl⟩
          calc time (first + length) ≤ time (j + 1) := clock.mono hOut
            _ ≤ time (first + k0) + ell := hTimeEll
            _ ≤ time (first + k0) + ((rem' + 1 : Nat) : ℝ≥0) * ell := by
              apply add_le_add le_rfl
              have h1 : (1 : ℝ≥0) ≤ ((rem' + 1 : Nat) : ℝ≥0) := by exact_mod_cast Nat.succ_pos rem'
              simpa using mul_le_mul_of_nonneg_right h1 (zero_le : (0 : ℝ≥0) ≤ ell)
        · push Not at hOut
          let k1 := j + 1 - first
          have hk1Eq : first + k1 = j + 1 := by omega
          have hk1Le : k1 ≤ length := by omega
          have hSendAck : epochAckSendsOn r first e k0 + 1 ≤ epochAckSendsOn r first e k1 := by
            have hMono : epochAckSendsOn r first e k0 ≤ epochAckSendsOn r first e (j - first) := by
              unfold epochAckSendsOn; exact word_rank_mono _ (by omega)
            have hStep : epochAckSendsOn r first e k1 = epochAckSendsOn r first e (j - first) + 1 := by
              have hIdx : k1 = (j - first) + 1 := by omega
              rw [hIdx]; unfold epochAckSendsOn; rw [word_rank_succ]
              have hAdd : first + (j - first) = j := by omega
              rw [hAdd, hEvJ]
              change taskOf G (G.source e) act = some (.inr (.inl ⟨e, rfl⟩)) at hMemC
              cases act with
              | send e' p =>
                simp only [taskOf] at hMemC
                split_ifs at hMemC with hOwn
                cases hP : p.payload with
                | ack _ =>
                  rw [hP] at hMemC
                  have hEqE : e' = e := by simpa using hMemC
                  simp [hEqE, hP]
                | work _ | finish => rw [hP] at hMemC; simp at hMemC
              | internal _ _ | respond _ _ | receive _ _ | stop _ => simp [taskOf] at hMemC
              | invoke _ x => exact x.elim
            omega
          have hRem1 : cap - epochAckSendsOn r first e k1 ≤ rem' := by
            have hB := hCapBound k0 hk0; omega
          obtain ⟨m, hk1m, hmLe, hTimeM, hResM⟩ := ih k1 hk1Le hRem1
          refine ⟨m, by omega, hmLe, ?_, hResM⟩
          calc time (first + m) ≤ time (first + k1) + (rem' : ℝ≥0) * ell := hTimeM
            _ = time (j + 1) + (rem' : ℝ≥0) * ell := by rw [hk1Eq]
            _ ≤ (time (first + k0) + ell) + (rem' : ℝ≥0) * ell := add_le_add hTimeEll le_rfl
            _ = time (first + k0) + ((rem' + 1 : Nat) : ℝ≥0) * ell := by
              push_cast; ring
      · by_cases hOut : first + length ≤ j + 1
        · refine ⟨length, hk0, le_rfl, ?_, Or.inl rfl⟩
          calc time (first + length) ≤ time (j + 1) := clock.mono hOut
            _ ≤ time (first + k0) + ell := hTimeJ.trans (add_le_add le_rfl hbLe)
            _ ≤ time (first + k0) + ((rem' + 1 : Nat) : ℝ≥0) * ell := by
              apply add_le_add le_rfl
              have h1 : (1 : ℝ≥0) ≤ ((rem' + 1 : Nat) : ℝ≥0) := by exact_mod_cast Nat.succ_pos rem'
              simpa using mul_le_mul_of_nonneg_right h1 (zero_le : (0 : ℝ≥0) ≤ ell)
        · push Not at hOut
          let k1 := j + 1 - first
          have hk1Eq : first + k1 = j + 1 := by omega
          have hk1Le : k1 ≤ length := by omega
          rw [← Path.poststate hEvJ] at hDis
          have hZero1 : (node (r.stateAt (first + k1)) (G.source e)).core.acks e = 0 := by
            by_contra hNe
            exact hDis (hk1Eq ▸ ack_task_enabled_of_acks_pos run noStops start window hk1Le e (Nat.pos_of_ne_zero hNe))
          refine ⟨k1, by omega, hk1Le, ?_, Or.inr hZero1⟩
          calc time (first + k1) = time (j + 1) := by rw [hk1Eq]
            _ ≤ time (first + k0) + ell := hTimeJ.trans (add_le_add le_rfl hbLe)
            _ ≤ time (first + k0) + ((rem' + 1 : Nat) : ℝ≥0) * ell := by
              apply add_le_add le_rfl
              have h1 : (1 : ℝ≥0) ≤ ((rem' + 1 : Nat) : ℝ≥0) := by exact_mod_cast Nat.succ_pos rem'
              simpa using mul_le_mul_of_nonneg_right h1 (zero_le : (0 : ℝ≥0) ≤ ell)
  exact hDrain (cap - epochAckSendsOn r first e k) k hk le_rfl

omit [Countable Node] [Countable Edge] in
private lemma fifo_received_head {s t : Config Node Edge} {e : Edge} {p : Packet}
    (step : (network G root width).step s (.receive e p) t) :
    transit s e = p :: transit t e := by
  have physical : Participates (PointToPoint.fifo e : Automaton (List Packet) (Act Node Edge))
      (transit s e) (.receive e p) (transit t e) := step.2 (.inr e)
  simpa [Participates, LabeledFIFO.channel, PointToPoint.port, SerialFIFO.single, SerialFIFO.channel] using physical

omit [Countable Node] [Countable Edge] in
private lemma fifo_appended {s t : Config Node Edge} {e : Edge} {p : Packet}
    (step : (network G root width).step s (.send e p) t) :
    transit t e = transit s e ++ [p] := by
  have physical : Participates (PointToPoint.fifo e : Automaton (List Packet) (Act Node Edge))
      (transit s e) (.send e p) (transit t e) := step.2 (.inr e)
  simpa [Participates, LabeledFIFO.channel, PointToPoint.port, SerialFIFO.single, SerialFIFO.channel] using physical

omit [Countable Node] [Countable Edge] in
private lemma fifo_other_action {s t : Config Node Edge} {e : Edge} {a : Act Node Edge}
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

/-- Concrete FIFO head-delivery cap `d_wire` + per-port transit occupancy bound `Q` yields
`WireDeliveryCap r time (Q * d_wire)` directly from `Admissible`. -/
theorem wire_delivery_cap_of_fifo_cap
    (run : r.IsExecution (network G root width))
    (clock : r.Admissible (tasks G root width) bound time)
    {Q : Nat} {d_wire : ℝ≥0}
    (hTransitLe : ∀ e n, (transit (r.stateAt n) e).length ≤ Q)
    (fifoCap : ∀ e : Edge, ∃ b, bound ⟨.inr e, ()⟩ = some b ∧ b.val ≤ d_wire) :
    WireDeliveryCap r time ((Q : ℝ≥0) * d_wire) := by
  intro e i p s hSend
  obtain ⟨bDur, hbEq, hbLe⟩ := fifoCap e
  have hPost : r.stateAt (i + 1) = s := by simp [Path.stateAt, hSend]
  have hApp : transit s e = transit (r.stateAt i) e ++ [p] :=
    fifo_appended (run.2 i (.send e p) s hSend)
  have hLen1 : (transit (r.stateAt i) e).length + 1 ≤ Q := by
    have hL := hTransitLe e (i + 1)
    rw [hPost, hApp, List.length_append, List.length_singleton] at hL
    exact hL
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
  have hHeadDeliver : ∀ k hd tl, transit (r.stateAt k) e = hd :: tl →
      ∃ j ≥ k, ∃ t suf, r.events.get? j = some (.receive e hd, t) ∧
        transit (r.stateAt (j + 1)) e = tl ++ suf ∧
        time (j + 1) ≤ time k + d_wire := by
    intro k hd tl hEq
    obtain ⟨j, hkj, ⟨actJ, tJ, hEvJ, hMemJ | hDisJ⟩, hTimeJ, hNoClose⟩ :=
      clock.firstClose hbEq (hFifoEnabled k hd tl hEq)
    all_goals
      have hBefore : ∀ m, k ≤ m → m ≤ j → ∃ suf, transit (r.stateAt m) e = hd :: (tl ++ suf) := by
        intro m hkm hmj
        induction m, hkm using Nat.le_induction with
        | base => exact ⟨[], by simpa using hEq⟩
        | succ m' hm' ihM =>
          obtain ⟨suf, hEq'⟩ := ihM (by omega)
          cases hEvM : r.events.get? m' with
          | none => exact ⟨suf, by simpa [Path.stateAt, hEvM] using hEq'⟩
          | some evM =>
            rcases evM with ⟨actM, uM⟩
            have hPM : r.stateAt (m' + 1) = uM := by simp [Path.stateAt, hEvM]
            have hStepM := run.2 m' actM uM hEvM
            cases actM with
            | send e' p' =>
              by_cases hEqE : e' = e
              · subst e'
                have hA := fifo_appended hStepM
                exact ⟨suf ++ [p'], by rw [hPM, hA, hEq']; simp [List.append_assoc]⟩
              · have hO := fifo_other_action hStepM (fun _ => ⟨fun h => hEqE (by injection h), by simp⟩)
                exact ⟨suf, by rw [hPM, hO]; exact hEq'⟩
            | receive e' p' =>
              by_cases hEqE : e' = e
              · subst e'
                exfalso
                exact hNoClose m' hm' (by omega)
                  ⟨.receive e p', uM, hEvM, Or.inl (by simp [tasks, PointToPoint.tasks, familyTaskPartition, PointToPoint.localTasks, LabeledFIFO.deliveryTask, PointToPoint.port])⟩
              · have hO := fifo_other_action hStepM (fun _ => ⟨by simp, fun h => hEqE (by injection h)⟩)
                exact ⟨suf, by rw [hPM, hO]; exact hEq'⟩
            | internal _ _ | respond _ _ | stop _ =>
              have hO := fifo_other_action (e := e) hStepM (fun _ => ⟨by simp, by simp⟩)
              exact ⟨suf, by rw [hPM, hO]; exact hEq'⟩
            | invoke _ x => exact x.elim
      obtain ⟨sufJ, hEqJ⟩ := hBefore j hkj le_rfl
    · cases actJ with
      | receive e' p' =>
        have hEqE : e' = e := by
          simpa [tasks, PointToPoint.tasks, familyTaskPartition, PointToPoint.localTasks, LabeledFIFO.deliveryTask, PointToPoint.port] using hMemJ
        subst e'
        have hHd := fifo_received_head (run.2 j (.receive e p') tJ hEvJ)
        rw [hEqJ] at hHd
        obtain ⟨hpEq, hTlEq⟩ := List.cons.inj hHd
        subst hpEq
        have hPJ : r.stateAt (j + 1) = tJ := by simp [Path.stateAt, hEvJ]
        exact ⟨j, hkj, tJ, sufJ, hEvJ, hPJ ▸ hTlEq.symm, hTimeJ.trans (add_le_add le_rfl hbLe)⟩
      | _ => simp [tasks, PointToPoint.tasks, familyTaskPartition, PointToPoint.localTasks, LabeledFIFO.deliveryTask, PointToPoint.port] at hMemJ
    · rw [← Path.poststate hEvJ] at hDisJ
      have hPJ : r.stateAt (j + 1) = tJ := by simp [Path.stateAt, hEvJ]
      have hStepJ := run.2 j actJ tJ hEvJ
      cases actJ with
      | send e' p' =>
        by_cases hEqE : e' = e
        · subst e'
          have hA := fifo_appended hStepJ
          exfalso; exact hDisJ (hFifoEnabled (j + 1) hd (tl ++ sufJ ++ [p']) (by rw [hPJ, hA, hEqJ]; simp [List.append_assoc]))
        · have hO := fifo_other_action hStepJ (fun _ => ⟨fun h => hEqE (by injection h), by simp⟩)
          exfalso; exact hDisJ (hFifoEnabled (j + 1) hd (tl ++ sufJ) (by rw [hPJ, hO]; exact hEqJ))
      | receive e' p' =>
        by_cases hEqE : e' = e
        · subst e'
          have hHd := fifo_received_head hStepJ
          rw [hEqJ] at hHd
          obtain ⟨hpEq, hTlEq⟩ := List.cons.inj hHd
          subst hpEq
          exact ⟨j, hkj, tJ, sufJ, hEvJ, hPJ ▸ hTlEq.symm, hTimeJ.trans (add_le_add le_rfl hbLe)⟩
        · have hO := fifo_other_action hStepJ (fun _ => ⟨by simp, fun h => hEqE (by injection h)⟩)
          exfalso; exact hDisJ (hFifoEnabled (j + 1) hd (tl ++ sufJ) (by rw [hPJ, hO]; exact hEqJ))
      | internal _ _ | respond _ _ | stop _ =>
        have hO := fifo_other_action (e := e) hStepJ (fun _ => ⟨by simp, by simp⟩)
        exfalso; exact hDisJ (hFifoEnabled (j + 1) hd (tl ++ sufJ) (by rw [hPJ, hO]; exact hEqJ))
      | invoke _ x => exact x.elim
  have hTrack : ∀ (preLen : Nat) (k : Nat) (pre suf : List Packet),
      pre.length ≤ preLen →
      transit (r.stateAt k) e = pre ++ p :: suf →
      ∃ j ≥ k, ∃ t, r.events.get? j = some (.receive e p, t) ∧
        time (j + 1) ≤ time k + ((preLen + 1 : Nat) : ℝ≥0) * d_wire := by
    intro preLen
    induction preLen with
    | zero =>
      intro k pre suf hPre0 hEq
      have hNil : pre = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hPre0)
      subst hNil; simp only [List.nil_append] at hEq
      obtain ⟨j, hkj, t, _, hEv, _, hTime⟩ := hHeadDeliver k p suf hEq
      exact ⟨j, hkj, t, hEv, by simpa using hTime⟩
    | succ preLen' ih =>
      intro k pre suf hPre hEq
      cases pre with
      | nil =>
        simp only [List.nil_append] at hEq
        obtain ⟨j, hkj, t, _, hEv, _, hTime⟩ := hHeadDeliver k p suf hEq
        refine ⟨j, hkj, t, hEv, hTime.trans (add_le_add le_rfl ?_)⟩
        have h1 : (1 : ℝ≥0) ≤ ((preLen' + 1 + 1 : Nat) : ℝ≥0) := by exact_mod_cast Nat.succ_pos (preLen' + 1)
        simpa using mul_le_mul_of_nonneg_right h1 (zero_le : (0 : ℝ≥0) ≤ d_wire)
      | cons hd pre' =>
        simp only [List.cons_append] at hEq
        obtain ⟨j1, hkj1, _, suf1, _, hNext1, hTime1⟩ := hHeadDeliver k hd (pre' ++ p :: suf) hEq
        have hNextEq : transit (r.stateAt (j1 + 1)) e = pre' ++ p :: (suf ++ suf1) := by
          rw [hNext1, List.append_assoc, List.cons_append]
        obtain ⟨j2, hj12, t2, hEv2, hTime2⟩ := ih (j1 + 1) pre' (suf ++ suf1) (by simp at hPre; omega) hNextEq
        refine ⟨j2, by omega, t2, hEv2, ?_⟩
        calc time (j2 + 1) ≤ time (j1 + 1) + ((preLen' + 1 : Nat) : ℝ≥0) * d_wire := hTime2
          _ ≤ (time k + d_wire) + ((preLen' + 1 : Nat) : ℝ≥0) * d_wire := add_le_add hTime1 le_rfl
          _ = time k + ((preLen' + 1 + 1 : Nat) : ℝ≥0) * d_wire := by push_cast; ring
  have hInitEq : transit (r.stateAt (i + 1)) e = transit (r.stateAt i) e ++ p :: [] := by
    rw [hPost, hApp]
  obtain ⟨j, hij, t, hRecv, hTime⟩ :=
    hTrack (transit (r.stateAt i) e).length (i + 1) (transit (r.stateAt i) e) [] le_rfl hInitEq
  refine ⟨j, by omega, t, hRecv, hTime.trans (add_le_add le_rfl ?_)⟩
  have hLeQ : (((transit (r.stateAt i) e).length + 1 : Nat) : ℝ≥0) ≤ (Q : ℝ≥0) := by exact_mod_cast hLen1
  exact mul_le_mul_of_nonneg_right hLeQ (zero_le : (0 : ℝ≥0) ≤ d_wire)

end EpochPortDeadlines


end DistributedAlgorithms.HybridBFS.Epochs

