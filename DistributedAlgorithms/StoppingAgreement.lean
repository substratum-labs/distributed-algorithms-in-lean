import DistributedAlgorithms.StoppingBounds

namespace DistributedAlgorithms.StoppingConsensus
variable {n : Nat} {V : Type} [DecidableEq V]
private theorem live_before {s : Schedule n} {v t} (h : live s (t+1) v = true) :
    live s t v = true := by
  cases eq : s v <;> simp_all [live] <;> omega

private theorem emitted_live {s : Schedule n} {g : PartialSends n} {t u v}
    (h : emitted s g t u v = true) : live s t u = true := by
  cases eq : s u with
  | none => simp [live,eq]
  | some k =>
    by_cases later : k < t
    · have := silent_after_crash s g u v k t eq later; simp_all
    · simp [live,eq,Nat.le_of_not_gt later]

private theorem emits_clean {s : Schedule n} {g : PartialSends n} {t u v}
    (clean : ∀ i, s i ≠ some t) (alive : live s t u = true) (ne : u ≠ v) :
    emitted s g t u v = true := by
  cases eq : s u with
  | none => simp [emitted,eq,ne]
  | some k =>
    have bound : t ≤ k := by simpa [live,eq] using alive
    have diff : k ≠ t := fun he => clean u (by rw [eq,he])
    simp [emitted,eq,ne,show t < k by omega]

/-- The sources of membership are either retention or a particular actual packet. -/
theorem received_iff (x : Fin n → V) (s : Schedule n) (g : PartialSends n) (t : Nat) (v : Fin n)
    (alive : live s (t+1) v = true) (a : V) :
    a ∈ run x s g (t+1) v ↔ a ∈ run x s g t v ∨
      ∃ u, emitted s g t u v = true ∧ a ∈ run x s g t u := by
  simp only [run,alive,ite_true,update,List.mem_eraseDups,List.mem_append,List.mem_flatMap,List.mem_finRange,true_and]
  apply or_congr_right
  refine ⟨?_,?_⟩
  · rintro ⟨u,h⟩
    cases he : emitted s g t u v <;> simp_all [packet] <;> exact ⟨u,he,h⟩
  · rintro ⟨u,he,h⟩
    exact ⟨u,by simpa [packet,he] using h⟩

/-- In a clean round a survivor sees the full union of sets held by the
processes alive at the start of that round. -/
theorem clean_round_union (x : Fin n → V) (s : Schedule n) (g : PartialSends n) (t : Nat)
    (clean : ∀ i, s i ≠ some t) (v : Fin n) (alive : live s (t+1) v = true) (a : V) :
    a ∈ run x s g (t+1) v ↔ ∃ u, live s t u = true ∧ a ∈ run x s g t u := by
  rw [received_iff _ _ _ _ _ alive]
  constructor
  · rintro (own | ⟨u,send,mem⟩)
    · exact ⟨v,live_before alive,own⟩
    · exact ⟨u,emitted_live send,mem⟩
  · rintro ⟨u,hu,mem⟩
    by_cases he : u=v
    · subst u; exact .inl mem
    · exact .inr ⟨u,emits_clean clean hu he,mem⟩

def EqualLiveSets (x : Fin n → V) (s : Schedule n) (g : PartialSends n) (t : Nat) : Prop :=
  ∀ u v, live s t u = true → live s t v = true → ∀ a, a ∈ run x s g t u ↔ a ∈ run x s g t v

theorem clean_agreement (x : Fin n → V) (s : Schedule n) (g : PartialSends n) (t : Nat)
    (clean : ∀ i, s i ≠ some t) : EqualLiveSets x s g (t+1) := by
  intro u v hu hv a
  exact (clean_round_union _ _ _ _ clean _ hu a).trans (clean_round_union _ _ _ _ clean _ hv a).symm

theorem equal_stable (x : Fin n → V) (s : Schedule n) (g : PartialSends n) (t : Nat)
    (agree : EqualLiveSets x s g t) : EqualLiveSets x s g (t+1) := by
  have unchanged (v : Fin n) (hv : live s (t+1) v = true) (a : V) :
      a ∈ run x s g (t+1) v ↔ a ∈ run x s g t v := by
    rw [received_iff _ _ _ _ _ hv]
    constructor
    · rintro (own | ⟨u,send,mem⟩)
      · exact own
      · exact (agree u v (emitted_live send) (live_before hv) a).mp mem
    · exact Or.inl
  intro u v hu hv a
  exact (unchanged u hu a).trans ((agree u v (live_before hu) (live_before hv) a).trans (unchanged v hv a).symm)

/-- Agreement by membership persists at every later boundary of the run. -/
theorem equalLiveSets_of_le (x : Fin n → V) (s : Schedule n) (g : PartialSends n)
    (r r' : Nat) (later : r ≤ r') (agree : EqualLiveSets x s g r) : EqualLiveSets x s g r' := by
  induction later with
  | refl => exact agree
  | step _ ih => exact equal_stable x s g _ ih

/-- Exercise 6.3. Agreement persists through the inclusive FloodSet deadline. -/
theorem exercise_6_3 (x : Fin n → V) (s : Schedule n) (g : PartialSends n)
    (f r r' : Nat) (later : r ≤ r') (_within_deadline : r' ≤ f + 1)
    (agree : EqualLiveSets x s g r) : EqualLiveSets x s g r' :=
  equalLiveSets_of_le x s g r r' later agree

private theorem singleton_choice (d val : V) (xs : List V)
    (has : val ∈ xs) (unique : ∀ y ∈ xs, y = val) : decideValue d xs = val := by
  cases xs with
  | nil => contradiction
  | cons x rest =>
    have hx := unique x (by simp)
    have others : rest.all (· == x) = true := List.all_eq_true.mpr (fun y hy => by
      have h := unique y (List.mem_cons_of_mem x hy)
      simp [hx,h])
    simp only [decideValue,others,ite_true]; exact hx

private theorem choice_or_default (d : V) (xs : List V) :
    decideValue d xs = d ∨ ∃ val, val ∈ xs ∧ (∀ y ∈ xs, y = val) ∧ decideValue d xs = val := by
  cases xs with
  | nil => exact Or.inl rfl
  | cons x rest =>
    by_cases all : rest.all (· == x) = true
    · refine .inr ⟨x,by simp,?_,by simp [decideValue,all]⟩
      intro y hy; rcases List.mem_cons.mp hy with eq | mem
      · exact eq
      · simpa using List.all_eq_true.mp all y mem
    · exact .inl (by simp [decideValue,all])

/-- Equality of the learned sets suffices for equality of the local decision. -/
theorem decideValue_ext (d : V) {xs ys : List V} (eq : ∀ a, a ∈ xs ↔ a ∈ ys) :
    decideValue d xs = decideValue d ys := by
  have transfer (as bs : List V) (ext : ∀ a, a ∈ as ↔ a ∈ bs)
      (h : ∃ val, val ∈ as ∧ (∀ y ∈ as, y = val) ∧ decideValue d as = val) :
      decideValue d as = decideValue d bs := by
    obtain ⟨val,mem,unique,chosen⟩ := h
    exact chosen.trans (singleton_choice d val bs ((ext val).mp mem)
      (fun y hy => unique y ((ext y).mpr hy))).symm
  rcases choice_or_default d xs with defX | singleX
  · rcases choice_or_default d ys with defY | singleY
    · exact defX.trans defY.symm
    · exact (transfer ys xs (fun a => (eq a).symm) singleY).symm
  · exact transfer xs ys eq singleX

/-- All boundary survivors hold the same set after f+1 completed rounds. -/
theorem sets_at_deadline (x : Fin n → V) (s : Schedule n) (g : PartialSends n)
    (f : Nat) (budget : (events s).length ≤ f) : EqualLiveSets x s g (f+1) := by
  obtain ⟨c,hc,clean⟩ := exists_clean_round s f budget
  exact equalLiveSets_of_le x s g (c+1) (f+1) hc (clean_agreement x s g c clean)

theorem agreement (x : Fin n → V) (s : Schedule n) (g : PartialSends n) (d : V)
    (f : Nat) (budget : (events s).length ≤ f) (u v : Fin n) (a b : V)
    (du : decision x s g d f u = some a) (dv : decision x s g d f v = some b) : a = b := by
  cases hu : live s (f+1) u <;> simp [decision,hu] at du
  cases hv : live s (f+1) v <;> simp [decision,hv] at dv
  exact du.symm.trans ((decideValue_ext d ((sets_at_deadline x s g f budget) u v hu hv)).trans dv)

theorem unanimous_validity (x : Fin n → V) (s : Schedule n) (g : PartialSends n)
    (d val : V) (all : ∀ i, x i = val) (f : Nat) (v : Fin n) (alive : live s (f+1) v = true) :
    decision x s g d f v = some val := by
  have has := retains_input x s g (f+1) v
  rw [all v] at has
  have unique y (mem : y ∈ run x s g (f+1) v) : y = val := by
    obtain ⟨u,hu⟩ := learned_origin x s g (f+1) v y mem
    exact hu.symm.trans (all u)
  simp [decision,alive,singleton_choice d val _ has unique]

/-- Before the deadline there is no decision; after it the boundary observation
persists, even if a process later crashes. -/
def observe (x : Fin n → V) (s : Schedule n) (g : PartialSends n) (d : V) (f t : Nat)
    (v : Fin n) : Option V := if f+1 ≤ t then decision x s g d f v else none

theorem termination (x : Fin n → V) (s : Schedule n) (g : PartialSends n) (d : V) (f : Nat)
    (v : Fin n) (nonfaulty : s v = none) :
    ∃ val, ∀ t ≥ f+1, observe x s g d f t v = some val := by
  refine ⟨decideValue d (run x s g (f+1) v), fun t ht => ?_⟩
  simp [observe,decision,live,nonfaulty,ht]

theorem observation_before (x : Fin n → V) (s : Schedule n) (g : PartialSends n) (d : V) (f t : Nat)
    (v : Fin n) (before : t < f+1) : observe x s g d f t v = none := by
  simp [observe,Nat.not_le_of_gt before]

theorem observation_irrevocable (x : Fin n → V) (s : Schedule n) (g : PartialSends n) (d : V)
    (f t u : Nat) (v : Fin n) (val : V) (later : t ≤ u) (decided : observe x s g d f t v = some val) :
    observe x s g d f u v = some val := by
  by_cases time : f+1 ≤ t
  · simpa only [observe,time,Nat.le_trans time later,ite_true] using decided
  · simp [observe,time] at decided

/-- Under f<n at least one process decides; all nonfaulty processes share
that decision, and every decision made at the boundary has the same value. -/
theorem stopping_consensus (x : Fin n → V) (s : Schedule n) (g : PartialSends n)
    (d : V) (f : Nat) (budget : (events s).length ≤ f) (lt : f < n) :
    ∃ v val, s v = none ∧ decision x s g d f v = some val ∧
      (∀ w, s w = none → decision x s g d f w = some val) ∧
      (∀ w b, decision x s g d f w = some b → b = val) := by
  obtain ⟨v,hv⟩ := exists_nonfaulty s budget lt
  have emittedDecision (w : Fin n) (hw : s w = none) : ∃ val, decision x s g d f w = some val := by
    exact ⟨decideValue d (run x s g (f+1) w),by simp [decision,live,hw]⟩
  obtain ⟨val,h⟩ := emittedDecision v hv
  refine ⟨v,val,hv,h,?_,fun w b hb => agreement x s g d f budget w v b val hb h⟩
  intro w hw
  obtain ⟨b,hb⟩ := emittedDecision w hw
  exact hb.trans (congrArg some (agreement x s g d f budget w v b val hb h))

end DistributedAlgorithms.StoppingConsensus
