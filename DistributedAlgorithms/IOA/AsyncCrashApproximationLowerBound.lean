import DistributedAlgorithms.IOA.AsyncCrashApproximationReplay
import Mathlib.Basic.Real.Basic

/-! # Crash resilience lower bound for asynchronous approximate agreement

Two groups that can each survive the other's initial crashes can decide in
isolation. In a no-crash execution, cross-group FIFO deliveries can be delayed
until after both decisions. The queues and all live actors are then served fairly.
-/

namespace DistributedAlgorithms.IOA.AsyncCrashApproximationLowerBound

open AsyncSetAgreementLowerBound

variable {n f : ℕ} {M S : Type}

/-- The lower bound needs only unanimous validity and agreement for decisions
of correct actors in admissible executions, together with termination. -/
structure Solves (N : AsyncNetProtocol n M ℝ S) (f : ℕ) (ε : ℝ) : Prop where
  unanimous : ∀ (v : ℝ) exec, N.LegalExec (fun _ => v) exec →
    AtMostKCrashes f exec → ProcessFair exec → N.DeliveryFair (fun _ => v) exec →
    ∀ p, ¬ CrashedIn exec p → ∀ t w,
      N.execDecisionAt (fun _ => v) exec t = some (p,w) → w = v
  agrees : ∀ u exec, N.LegalExec u exec → AtMostKCrashes f exec →
    ProcessFair exec → N.DeliveryFair u exec →
    ∀ p q, ¬ CrashedIn exec p → ¬ CrashedIn exec q → ∀ t s v w,
      N.execDecisionAt u exec t = some (p,v) →
      N.execDecisionAt u exec s = some (q,w) → |w - v| ≤ ε
  terminates : ∀ u exec, N.LegalExec u exec → AtMostKCrashes f exec →
    ProcessFair exec → N.DeliveryFair u exec →
    ∀ p, ¬ CrashedIn exec p → ∃ t v, N.execDecisionAt u exec t = some (p,v)

private theorem half_partition (hn : 2 ≤ n) (hbound : n ≤ 2*f) :
    ∃ (g h : Finset (Fin n)), Disjoint g h ∧ g.Nonempty ∧ h.Nonempty ∧
      (gᶜ : Finset (Fin n)).card ≤ f ∧ (hᶜ : Finset (Fin n)).card ≤ f := by
  classical
  let k := n / 2
  have hpos : 0 < k := by dsimp [k]; omega
  have hlt : k < n := by dsimp [k]; omega
  have leftSize : k ≤ f := by dsimp [k]; omega
  have rightSize : n - k ≤ f := by dsimp [k]; omega
  let g := Finset.univ.filter (fun p : Fin n => p.val < k)
  let h : Finset (Fin n) := gᶜ
  have hg (p : Fin n) : p ∈ g ↔ p.val < k := by simp [g]
  have hh (p : Fin n) : p ∈ h ↔ k ≤ p.val := by simp [h, hg]
  refine ⟨g, h, (Finset.disjoint_left.mpr fun _ hi hj => (hh _).mp hj |>.not_gt ((hg _).mp hi)), ⟨⟨0, by omega⟩, (hg _).2 hpos⟩,
    ⟨⟨k, hlt⟩, (hh _).2 le_rfl⟩, ?_, ?_⟩
  · calc
      h.card ≤ (Finset.range (n-k)).card := by
        apply Finset.card_le_card_of_injOn (fun p : Fin n => p.val - k)
        · intro p hp
          have hpk := (hh p).mp hp
          apply Finset.mem_range.mpr
          change p.val - k < n - k
          have := p.isLt
          omega
        · intro p hp q hq heq
          have hpk := (hh p).mp hp
          have hqk := (hh q).mp hq
          apply Fin.ext
          dsimp at heq
          omega
      _ ≤ f := by simpa using rightSize
  · rw [show hᶜ = g by simp [h]]
    calc
      g.card ≤ (Finset.range k).card :=
        Finset.card_le_card_of_injOn Fin.val
          (fun p hp => Finset.mem_range.mpr ((hg p).mp hp))
          (fun _ _ _ _ heq => Fin.ext heq)
      _ ≤ f := by simpa using leftSize

private theorem solo_decision (N : AsyncNetProtocol n M ℝ S) {ε : ℝ}
    (sol : Solves N f ε) {g : Finset (Fin n)} {q : Fin n}
    (hq : q ∈ g) (budget : (gᶜ : Finset (Fin n)).card ≤ f) (v : ℝ) :
    ∃ exec t, N.LegalExec (fun _ => v) exec ∧
      (∀ r p, exec r = .proc p → p ∈ g) ∧
      (∀ r p, exec r = .crash p → p ∉ g) ∧
      N.execDecisionAt (fun _ => v) exec t = some (q,v) := by
  classical
  obtain ⟨exec, leg, pf, df, hc, proc⟩ := solo_execution N hq (fun _ => v)
  have atMost : AtMostKCrashes f exec :=
    ⟨gᶜ, budget, fun p hp => Finset.mem_compl.mpr ((hc p).mp hp)⟩
  have live : ¬ CrashedIn exec q := fun h => (hc q).mp h hq
  obtain ⟨t,w,hw⟩ := sol.terminates _ exec leg atMost pf df q live
  have hv := sol.unanimous v exec leg atMost pf df q live t w hw
  exact ⟨exec,t,leg,proc,fun r p he => (hc p).mp ⟨r,he⟩, hv ▸ hw⟩

private theorem take_marked (xs ys : List (NetStep n)) (s : NetStep n) :
    ((xs ++ s :: ys).take xs.length) = xs := by simp

private theorem marked_step (xs ys : List (NetStep n)) (s : NetStep n) :
    (xs ++ s :: ys)[xs.length]'(by simp) = s := by
  rw [List.getElem_append_right (by omega)]
  simp

/-- When at least half of a population of two or more can crash, no
deterministic FIFO protocol solves approximate agreement over the reals.
The combined execution has no crashes and eventually delivers every queued
occurrence. In particular the two disagreeing decisions are by correct actors. -/
theorem no_approximate_agreement_at_half (N : AsyncNetProtocol n M ℝ S) {ε : ℝ}
    (hn : 2 ≤ n) (hbound : n ≤ 2*f) (positive : 0 < ε) : ¬ Solves N f ε := by
  classical
  intro sol
  obtain ⟨g,h,disj,⟨p,hp⟩,⟨q,hq⟩,budgetG,budgetH⟩ := half_partition hn hbound
  let u : Fin n → ℝ := fun i => if i ∈ g then 0 else ε+1
  obtain ⟨_,_,legalG,procG,crashG,decG⟩ := solo_decision N sol hp budgetG 0
  obtain ⟨_,_,legalH,procH,crashH,decH⟩ := solo_decision N sol hq budgetH (ε+1)
  have eqG : SameSide g (N.initConfig (fun _ => 0)) (N.initConfig u) :=
    sameSide_initConfig N (by intro i hi; simp [u, hi])
  have eqH : SameSide h (N.initConfig (fun _ => ε+1)) (N.initConfig u) :=
    sameSide_initConfig N (by
      intro i hi
      have hg : i ∉ g := fun hg => Finset.disjoint_left.mp disj hg hi
      simp [u, hg])
  obtain ⟨_,xs,legalXs,insideXs,enabledP,decP,_⟩ :=
    replay_solo_decision N legalG procG crashG eqG decG
  let left := xs ++ [.proc p]
  have insideLeft : ∀ a ∈ left, Internal g a := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact insideXs a ha
    · have he : a = .proc p := by simpa using ha
      simpa [he, Internal] using hp
  have legalLeft : N.AllEnabled (N.initConfig u) left := by
    apply (allEnabled_append_local N _ _ _).mpr
    exact ⟨legalXs, enabledP, trivial⟩
  have rightStart :
      SameSide h (N.initConfig (fun _ => ε+1)) (N.runConfig (N.initConfig u) left) :=
    eqH.trans (sameSide_runConfig_of_disjoint N disj.symm _ insideLeft)
  obtain ⟨_,ys,legalYs,insideYs,enabledQ,decQ,_⟩ :=
    replay_solo_decision N legalH procH crashH rightStart decH
  let steps := (left ++ ys) ++ [.proc q]
  have legalSteps : N.AllEnabled (N.initConfig u) steps := by
    apply (allEnabled_append_local N _ _ _).mpr
    refine ⟨(allEnabled_append_local N _ _ _).mpr ⟨legalLeft,legalYs⟩, ?_, trivial⟩
    rwa [runConfig_append_local]
  have noCrash (i : Fin n) : .crash i ∉ steps := by
    intro hm
    rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_append.mp hm with hm | hm
      · exact (insideLeft _ hm).elim
      · exact (insideYs _ hm).elim
    · simp at hm
  obtain ⟨exec,leg,pfair,dfair,correct,replay⟩ := extend_all N p steps u legalSteps noCrash
  have stepsP : steps = xs ++ .proc p :: (ys ++ [.proc q]) := by simp [steps, left, List.append_assoc]
  have first : N.execDecisionAt u exec xs.length = some (p,0) := by
    have ht : xs.length < steps.length := by rw [stepsP]; simp
    obtain ⟨act,pre⟩ := replay xs.length ht
    have act' : exec xs.length = .proc p := by
      rw [act]
      simpa only [steps, left, List.append_assoc, List.singleton_append] using
        marked_step xs (ys ++ [NetStep.proc q]) (.proc p)
    have pre' : N.execConfig u exec xs.length = N.runConfig (N.initConfig u) xs := by
      rw [pre, stepsP, take_marked]
    simpa [AsyncNetProtocol.execDecisionAt, act', pre'] using decP
  have second : N.execDecisionAt u exec (left ++ ys).length = some (q,ε+1) := by
    have ht : (left ++ ys).length < steps.length := by simp [steps]
    obtain ⟨act,pre⟩ := replay (left ++ ys).length ht
    have act' : exec (left ++ ys).length = .proc q := act.trans (marked_step _ [] _)
    have pre' : N.execConfig u exec (left ++ ys).length =
        N.runConfig (N.runConfig (N.initConfig u) left) ys := by
      rw [pre, show steps = (left ++ ys) ++ NetStep.proc q :: [] by rfl,
        take_marked, runConfig_append_local]
    rw [AsyncNetProtocol.execDecisionAt, act', pre']
    exact decQ
  have bound : AtMostKCrashes f exec := ⟨∅, by simp, fun i hi => (correct i hi).elim⟩
  have hag := sol.agrees u exec leg bound pfair dfair p q (correct p) (correct q)
    xs.length (left ++ ys).length 0 (ε+1) first second
  rw [sub_zero, abs_of_pos (by linarith)] at hag
  linarith


end DistributedAlgorithms.IOA.AsyncCrashApproximationLowerBound
