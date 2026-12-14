import DistributedAlgorithms.IOA.GeneralTimedFamily

/-! Finite-family delay-equivalent timed-trace composition and projection for
arbitrary finite compatible families of general timed automata, following Lynch,
*Distributed Algorithms*, §23.2.3.

We prove full compositionality (`hasFiniteTrace_family_iff` and
`hasAdmissibleTrace_family_iff`) by induction on the length of a finite cover of
the index type, splitting off one component against the complementary subfamily
product and reusing the binary composition theorems from `GeneralTimedTrace` and
`GeneralTimedAdmissible`. Empty families are handled directly. -/

namespace DistributedAlgorithms.IOA.GeneralTimedFamily

open Classical
open GeneralTimedTrace GeneralTimedAdmissible

/-! ### Elementary Helpers -/

private theorem observe_final_ge {S Act : Type} {A : GeneralTimed.Automaton S Act}
    {s t : S} {events : List (GeneralTimed.Event Act)}
    (run : GeneralTimed.Execution A s events t) (now : Real) :
    now ≤ (GeneralTimed.observe A.role now events).2 := by
  induction run generalizing now with
  | nil _ => exact le_refl now
  | @cons s mid t event tail step _ ih =>
    cases event with
    | wait d =>
      have hpos : 0 < d := A.delay_pos step
      have hle : now + d ≤ (GeneralTimed.observe A.role (now + d) tail).2 := ih (now + d)
      change now ≤ (GeneralTimed.observe A.role (now + d) tail).2
      linarith
    | act a =>
      have hle : now ≤ (GeneralTimed.observe A.role now tail).2 := ih now
      change now ≤ (GeneralTimed.observe A.role now tail).2
      exact hle

private theorem projectTimedTrace_comp {Act : Type} (role₁ role₂ : Act → Role)
    (himp : ∀ a, GeneralTimed.visible role₂ a = true →
      GeneralTimed.visible role₁ a = true)
    (tr : List (Act × Real)) :
    projectTimedTrace role₂ (projectTimedTrace role₁ tr) =
      projectTimedTrace role₂ tr := by
  induction tr with
  | nil => rfl
  | cons hd tl ih =>
    unfold projectTimedTrace at ih ⊢
    cases h2 : GeneralTimed.visible role₂ hd.1 with
    | true =>
      have h1 : GeneralTimed.visible role₁ hd.1 = true := himp hd.1 h2
      simp [h1, h2, ih]
    | false =>
      cases h1 : GeneralTimed.visible role₁ hd.1 with
      | true => simp [h1, h2, ih]
      | false => simp [h1, h2, ih]

private theorem familyRole_eq_output_iff {ι Act : Type} {S : ι → Type}
    (A : (i : ι) → GeneralTimed.Automaton (S i) Act) (a : Act) :
    familyRole A a = .output ↔ ∃ i, (A i).role a = .output := by
  unfold familyRole
  by_cases out : ∃ i, (A i).role a = .output
  · rw [ite_eq_left out]
    exact ⟨fun _ => out, fun _ => rfl⟩
  · rw [ite_eq_right out]
    by_cases priv : ∃ i, (A i).role a = .internal
    · rw [ite_eq_left priv]
      exact ⟨(fun h => by cases h), fun h => (out h).elim⟩
    · rw [ite_eq_right priv]
      by_cases inp : ∃ i, (A i).role a = .input
      · rw [ite_eq_left inp]
        exact ⟨(fun h => by cases h), fun h => (out h).elim⟩
      · rw [ite_eq_right inp]
        exact ⟨(fun h => by cases h), fun h => (out h).elim⟩

private theorem exists_internal_of_familyRole_internal {ι Act : Type} {S : ι → Type}
    (A : (i : ι) → GeneralTimed.Automaton (S i) Act) (a : Act)
    (h : familyRole A a = .internal) :
    ∃ i, (A i).role a = .internal := by
  unfold familyRole at h
  by_cases out : ∃ i, (A i).role a = .output
  · rw [ite_eq_left out] at h
    cases h
  · rw [ite_eq_right out] at h
    by_cases priv : ∃ i, (A i).role a = .internal
    · exact priv
    · rw [ite_eq_right priv] at h
      by_cases inp : ∃ i, (A i).role a = .input
      · rw [ite_eq_left inp] at h
        cases h
      · rw [ite_eq_right inp] at h
        cases h

private theorem exists_input_of_familyRole_input {ι Act : Type} {S : ι → Type}
    (A : (i : ι) → GeneralTimed.Automaton (S i) Act) (a : Act)
    (h : familyRole A a = .input) :
    ∃ i, (A i).role a = .input := by
  unfold familyRole at h
  by_cases out : ∃ i, (A i).role a = .output
  · rw [ite_eq_left out] at h
    cases h
  · rw [ite_eq_right out] at h
    by_cases priv : ∃ i, (A i).role a = .internal
    · rw [ite_eq_left priv] at h
      cases h
    · rw [ite_eq_right priv] at h
      by_cases inp : ∃ i, (A i).role a = .input
      · exact inp
      · rw [ite_eq_right inp] at h
        cases h

/-! ### Empty Family Base Cases -/

private theorem familyRole_empty {ι Act : Type} {S : ι → Type}
    (A : (i : ι) → GeneralTimed.Automaton (S i) Act)
    (hempty : ι → False) (a : Act) :
    familyRole A a = .absent :=
  (familyRole_absent_iff A a).mpr (fun i => (hempty i).elim)

private theorem visible_empty {ι Act : Type} {S : ι → Type}
    (A : (i : ι) → GeneralTimed.Automaton (S i) Act)
    (hempty : ι → False) (a : Act) :
    GeneralTimed.visible (familyRole A) a = false := by
  simp [GeneralTimed.visible, familyRole_empty A hempty a]

private theorem trace_nil_of_empty {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    (compat : FamilyCompatible A) (hempty : ι → False)
    {tr : List (Act × Real)}
    (hvis : ∀ entry ∈ tr, GeneralTimed.visible (product A compat).role entry.1 = true) :
    tr = [] := by
  cases tr with
  | nil => rfl
  | cons entry tl =>
    have hv := hvis entry (List.Mem.head tl)
    have hf : GeneralTimed.visible (product A compat).role entry.1 = false :=
      visible_empty A hempty entry.1
    rw [hf] at hv
    cases hv

private theorem hasFiniteTrace_empty {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    (compat : FamilyCompatible A) (hempty : ι → False)
    (obs : List (Act × Real) × Real)
    (h0 : 0 ≤ obs.2)
    (hvis : ∀ entry ∈ obs.1, GeneralTimed.visible (product A compat).role entry.1 = true) :
    HasFiniteTrace (product A compat) obs := by
  have hnil : obs.1 = [] := trace_nil_of_empty compat hempty hvis
  let s₀ : (i : ι) → S i := fun i => (hempty i).elim
  have hinit : (product A compat).initial s₀ := fun i => (hempty i).elim
  by_cases hpos : 0 < obs.2
  · refine ⟨s₀, [.wait obs.2], s₀, ⟨hinit, ?_⟩, ?_⟩
    · exact GeneralTimed.Execution.cons ⟨hpos, fun i => (hempty i).elim⟩
        (GeneralTimed.Execution.nil s₀)
    · apply Prod.ext
      · exact hnil.symm
      · change 0 + obs.2 = obs.2
        linarith
  · refine ⟨s₀, [], s₀, ⟨hinit, GeneralTimed.Execution.nil s₀⟩, ?_⟩
    apply Prod.ext
    · exact hnil.symm
    · change (0 : Real) = obs.2
      linarith

private theorem hasAdmissibleTrace_empty {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    (compat : FamilyCompatible A) (hempty : ι → False)
    (β : UnitTimedTrace Act)
    (hwf : WellFormedUnitTrace (product A compat).role β) :
    HasAdmissibleTrace (product A compat) β := by
  rw [hasAdmissibleTrace_iff_hasLinkedAdmissibleTrace]
  let s₀ : (i : ι) → S i := fun i => (hempty i).elim
  let L : LinkedUnitExecution (product A compat) := {
    state := fun _ => s₀
    events := fun _ => [.wait 1]
    initial := fun i => (hempty i).elim
    exec := fun _ =>
      GeneralTimed.Execution.cons ⟨by linarith, fun i => (hempty i).elim⟩
        (GeneralTimed.Execution.nil s₀)
    endTime := fun n => by
      change (n : Real) + 1 = ((n + 1 : Nat) : Real)
      rw [Nat.cast_add, Nat.cast_one]
    strict := fun _ entry hmem => by
      change entry ∈ ([] : List (Act × Real)) at hmem
      cases hmem
  }
  refine ⟨L, ?_⟩
  funext n
  exact (trace_nil_of_empty compat hempty (hwf n).2.1).symm

/-! ### Cover Restriction and Subfamily Split Helpers -/

private noncomputable def restrictCover {ι : Type} (j : ι) :
    List ι → List {i : ι // i ≠ j}
  | [] => []
  | x :: xs =>
      if h : x = j then restrictCover j xs
      else ⟨x, h⟩ :: restrictCover j xs

private theorem restrictCover_length_le {ι : Type} (j : ι) (xs : List ι) :
    (restrictCover j xs).length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    unfold restrictCover
    by_cases h : x = j
    · rw [dite_eq_left h]
      exact Nat.le_trans ih (Nat.le_succ xs.length)
    · rw [dite_eq_right h]
      exact Nat.succ_le_succ ih

private theorem mem_restrictCover {ι : Type} (j : ι) {xs : List ι}
    {i : {k : ι // k ≠ j}} (hmem : i.1 ∈ xs) :
    i ∈ restrictCover j xs := by
  induction xs with
  | nil => cases hmem
  | cons x xs ih =>
    unfold restrictCover
    by_cases hx : x = j
    · rw [dite_eq_left hx]
      rcases List.mem_cons.mp hmem with heq | htl
      · exact (i.2 (heq.trans hx)).elim
      · exact ih htl
    · rw [dite_eq_right hx]
      rcases List.mem_cons.mp hmem with heq | htl
      · exact List.mem_cons.mpr (Or.inl (Subtype.ext heq))
      · exact List.mem_cons.mpr (Or.inr (ih htl))

private theorem mem_restrictCover_of_cons {ι : Type} (j : ι) {rest : List ι}
    (hcover : ∀ i, i ∈ j :: rest) (i : {k : ι // k ≠ j}) :
    i ∈ restrictCover j rest := by
  apply mem_restrictCover j
  rcases List.mem_cons.mp (hcover i.1) with heq | hmem
  · exact (i.2 heq).elim
  · exact hmem

private theorem subFamilyCompatible {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    (compat : FamilyCompatible A) (j : ι) :
    FamilyCompatible (fun i : {k : ι // k ≠ j} => A i.1) where
  finite := by
    obtain ⟨indices, hindices⟩ := compat.finite
    exact ⟨restrictCover j indices, fun i => mem_restrictCover j (hindices i.1)⟩
  pairwise := fun i₁ i₂ hne =>
    compat.pairwise i₁.1 i₂.1 (fun h => hne (Subtype.ext h))

private theorem splitCompatible {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    (compat : FamilyCompatible A) (j : ι) :
    GeneralTimed.Compatible (A j)
      (product (fun i : {k : ι // k ≠ j} => A i.1) (subFamilyCompatible compat j)) := by
  intro a
  refine ⟨?_, ?_, ?_⟩
  · intro hj hB
    obtain ⟨i, hi⟩ :=
      (familyRole_eq_output_iff (fun i : {k : ι // k ≠ j} => A i.1) a).mp hB
    exact (compat.pairwise j i.1 i.2.symm a).1 hj hi
  · intro hj
    apply (familyRole_absent_iff (fun i : {k : ι // k ≠ j} => A i.1) a).mpr
    intro i
    exact (compat.pairwise j i.1 i.2.symm a).2.1 hj
  · intro hB
    obtain ⟨i, hi⟩ :=
      exists_internal_of_familyRole_internal (fun i : {k : ι // k ≠ j} => A i.1) a hB
    exact (compat.pairwise j i.1 i.2.symm a).2.2 hi

private theorem split_role_eq {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    (compat : FamilyCompatible A) (j : ι) (a : Act) :
    (GeneralTimed.product (A j)
      (product (fun i : {k : ι // k ≠ j} => A i.1) (subFamilyCompatible compat j))
      (splitCompatible compat j)).role a =
      (product A compat).role a := by
  let subA : (i : {k : ι // k ≠ j}) → GeneralTimed.Automaton (S i.1) Act := fun i => A i.1
  have hcomp := splitCompatible compat j a
  change combinedRole ((A j).role a) (familyRole subA a) = familyRole A a
  have hnot_out : familyRole subA a ≠ .output → (A j).role a ≠ .output →
      familyRole A a ≠ .output := by
    intro hsub hj hout
    obtain ⟨k, hk⟩ := (familyRole_eq_output_iff A a).mp hout
    by_cases hkj : k = j
    · cases hkj
      exact hj hk
    · exact hsub ((familyRole_eq_output_iff subA a).mpr ⟨⟨k, hkj⟩, hk⟩)
  cases hj : (A j).role a with
  | output =>
    have hout : familyRole A a = .output :=
      (familyRole_eq_output_iff A a).mpr ⟨j, hj⟩
    cases hB : familyRole subA a with
    | output => exact (hcomp.1 hj hB).elim
    | internal =>
      have habs := hcomp.2.2 hB
      rw [hj] at habs
      cases habs
    | input => exact hout.symm
    | absent => exact hout.symm
  | internal =>
    have habs : familyRole subA a = .absent := hcomp.2.1 hj
    rw [habs]
    have hfam := familyRole_of_participant compat j a
    rw [hj] at hfam
    exact hfam.symm
  | input =>
    have hfam := familyRole_of_participant compat j a
    rw [hj] at hfam
    cases hB : familyRole subA a with
    | internal =>
      have habs := hcomp.2.2 hB
      rw [hj] at habs
      cases habs
    | output =>
      obtain ⟨i, hi⟩ := (familyRole_eq_output_iff subA a).mp hB
      have hout : familyRole A a = .output :=
        (familyRole_eq_output_iff A a).mpr ⟨i.1, hi⟩
      exact hout.symm
    | input =>
      rcases hfam with hin | hout
      · exact hin.symm
      · exact (hnot_out (by rw [hB]; intro h; cases h) (by rw [hj]; intro h; cases h) hout).elim
    | absent =>
      rcases hfam with hin | hout
      · exact hin.symm
      · exact (hnot_out (by rw [hB]; intro h; cases h) (by rw [hj]; intro h; cases h) hout).elim
  | absent =>
    cases hB : familyRole subA a with
    | output =>
      obtain ⟨i, hi⟩ := (familyRole_eq_output_iff subA a).mp hB
      have hout : familyRole A a = .output :=
        (familyRole_eq_output_iff A a).mpr ⟨i.1, hi⟩
      exact hout.symm
    | internal =>
      obtain ⟨i, hi⟩ := exists_internal_of_familyRole_internal subA a hB
      have hfam := familyRole_of_participant compat i.1 a
      rw [hi] at hfam
      exact hfam.symm
    | input =>
      obtain ⟨i, hi⟩ := exists_input_of_familyRole_input subA a hB
      have hfam := familyRole_of_participant compat i.1 a
      rw [hi] at hfam
      rcases hfam with hin | hout
      · exact hin.symm
      · exact (hnot_out (by rw [hB]; intro h; cases h) (by rw [hj]; intro h; cases h) hout).elim
    | absent =>
      have hallsub := (familyRole_absent_iff subA a).mp hB
      have habs : familyRole A a = .absent := by
        apply (familyRole_absent_iff A a).mpr
        intro i
        by_cases hij : i = j
        · cases hij
          exact hj
        · exact hallsub ⟨i, hij⟩
      exact habs.symm

private theorem projectObservation_subcomponent {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    (compat : FamilyCompatible A) (j : ι) (i : {k : ι // k ≠ j})
    (obs : List (Act × Real) × Real) :
    projectObservation (A i.1)
      (projectObservation
        (product (fun k : {m : ι // m ≠ j} => A k.1) (subFamilyCompatible compat j))
        obs) =
      projectObservation (A i.1) obs := by
  apply Prod.ext
  · exact projectTimedTrace_comp _ _
      (fun a ha => ((visible_component_iff (subFamilyCompatible compat j) i a).mp ha).1)
      obs.1
  · rfl

private theorem projectUnitTrace_subcomponent {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    (compat : FamilyCompatible A) (j : ι) (i : {k : ι // k ≠ j})
    (β : UnitTimedTrace Act) :
    projectUnitTrace (A i.1).role
      (projectUnitTrace
        (product (fun k : {m : ι // m ≠ j} => A k.1) (subFamilyCompatible compat j)).role
        β) =
      projectUnitTrace (A i.1).role β := by
  funext n
  exact projectTimedTrace_comp _ _
    (fun a ha => ((visible_component_iff (subFamilyCompatible compat j) i a).mp ha).1)
    (β n)

/-! ### State Equivalence and Execution Transfer -/

private def splitState {ι : Type} {S : ι → Type} (j : ι) (s : (i : ι) → S i) :
    S j × ((i : {k : ι // k ≠ j}) → S i.1) :=
  (s j, fun i => s i.1)

private noncomputable def joinState {ι : Type} {S : ι → Type} (j : ι)
    (p : S j × ((i : {k : ι // k ≠ j}) → S i.1)) : (i : ι) → S i :=
  fun i => if h : j = i then h ▸ p.1 else p.2 ⟨i, fun e => h e.symm⟩

private theorem joinState_self {ι : Type} {S : ι → Type} (j : ι)
    (p : S j × ((i : {k : ι // k ≠ j}) → S i.1)) :
    joinState j p j = p.1 :=
  dite_eq_left rfl

private theorem joinState_ne {ι : Type} {S : ι → Type} (j : ι)
    (p : S j × ((i : {k : ι // k ≠ j}) → S i.1))
    (i : {k : ι // k ≠ j}) :
    joinState j p i.1 = p.2 i :=
  dite_eq_right (fun h => i.2 h.symm)

private theorem splitState_joinState {ι : Type} {S : ι → Type} (j : ι)
    (p : S j × ((i : {k : ι // k ≠ j}) → S i.1)) :
    splitState j (joinState j p) = p := by
  apply Prod.ext
  · exact joinState_self j p
  · funext i
    exact joinState_ne j p i

private theorem split_initial_iff {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    (compat : FamilyCompatible A) (j : ι)
    (s : (i : ι) → S i) :
    (product A compat).initial s ↔
      (GeneralTimed.product (A j)
        (product (fun i : {k : ι // k ≠ j} => A i.1) (subFamilyCompatible compat j))
        (splitCompatible compat j)).initial (splitState j s) := by
  constructor
  · intro hs
    exact ⟨hs j, fun i => hs i.1⟩
  · rintro ⟨hj, hrest⟩ i
    by_cases h : j = i
    · cases h
      exact hj
    · exact hrest ⟨i, fun e => h e.symm⟩

private theorem participates_subproduct_iff {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    (compat : FamilyCompatible A) (j : ι)
    {s t : (i : ι) → S i} (a : Act) :
    GeneralTimed.Participates
        (product (fun i : {k : ι // k ≠ j} => A i.1) (subFamilyCompatible compat j))
        (fun i => s i.1) a (fun i => t i.1) ↔
      ∀ i : {k : ι // k ≠ j}, GeneralTimed.Participates (A i.1) (s i.1) a (t i.1) := by
  let subA : (i : {k : ι // k ≠ j}) → GeneralTimed.Automaton (S i.1) Act := fun i => A i.1
  let B := product subA (subFamilyCompatible compat j)
  change GeneralTimed.Participates B (fun i => s i.1) a (fun i => t i.1) ↔ _
  by_cases hB : B.role a = .absent
  · have hall : ∀ i : {k : ι // k ≠ j}, (A i.1).role a = .absent :=
      (familyRole_absent_iff subA a).mp hB
    constructor
    · intro hpart i
      have heq : (fun k : {m : ι // m ≠ j} => t k.1) = (fun k : {m : ι // m ≠ j} => s k.1) := by
        simpa [GeneralTimed.Participates, hB] using hpart
      have hti : t i.1 = s i.1 := congrFun heq i
      simpa [GeneralTimed.Participates, hall i] using hti
    · intro hallpart
      have heq : (fun k : {m : ι // m ≠ j} => t k.1) = (fun k : {m : ι // m ≠ j} => s k.1) := by
        funext i
        simpa [GeneralTimed.Participates, hall i] using hallpart i
      simpa [GeneralTimed.Participates, hB] using heq
  · constructor
    · intro hpart
      have hdisc : B.discrete (fun i => s i.1) a (fun i => t i.1) := by
        simpa [GeneralTimed.Participates, hB] using hpart
      exact hdisc.2
    · intro hallpart
      have hdisc : B.discrete (fun i => s i.1) a (fun i => t i.1) := ⟨hB, hallpart⟩
      simpa [GeneralTimed.Participates, hB] using hdisc

private theorem split_step_iff {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    (compat : FamilyCompatible A) (j : ι)
    {s t : (i : ι) → S i} (event : GeneralTimed.Event Act) :
    GeneralTimed.Step (product A compat) s event t ↔
      GeneralTimed.Step
        (GeneralTimed.product (A j)
          (product (fun i : {k : ι // k ≠ j} => A i.1) (subFamilyCompatible compat j))
          (splitCompatible compat j))
        (splitState j s) event (splitState j t) := by
  cases event with
  | wait d =>
    constructor
    · rintro ⟨hpos, hall⟩
      exact ⟨hall j, hpos, fun i => hall i.1⟩
    · rintro ⟨hj, hpos, hrest⟩
      refine ⟨hpos, fun i => ?_⟩
      by_cases h : j = i
      · cases h
        exact hj
      · exact hrest ⟨i, fun e => h e.symm⟩
  | act a =>
    have hrole := split_role_eq compat j a
    have hsub := participates_subproduct_iff compat j (s := s) (t := t) a
    constructor
    · rintro ⟨hne, hall⟩
      refine ⟨?_, hall j, hsub.mpr (fun i => hall i.1)⟩
      change (GeneralTimed.product (A j)
        (product (fun i : {k : ι // k ≠ j} => A i.1) (subFamilyCompatible compat j))
        (splitCompatible compat j)).role a ≠ .absent
      rw [hrole]
      exact hne
    · rintro ⟨hne, hj, hrest⟩
      change (GeneralTimed.product (A j)
        (product (fun i : {k : ι // k ≠ j} => A i.1) (subFamilyCompatible compat j))
        (splitCompatible compat j)).role a ≠ .absent at hne
      rw [hrole] at hne
      have hallsub := hsub.mp hrest
      refine ⟨hne, fun i => ?_⟩
      by_cases h : j = i
      · cases h
        exact hj
      · exact hallsub ⟨i, fun e => h e.symm⟩

private theorem split_initial_join_iff {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    (compat : FamilyCompatible A) (j : ι)
    (p : S j × ((i : {k : ι // k ≠ j}) → S i.1)) :
    (product A compat).initial (joinState j p) ↔
      (GeneralTimed.product (A j)
        (product (fun i : {k : ι // k ≠ j} => A i.1) (subFamilyCompatible compat j))
        (splitCompatible compat j)).initial p := by
  rw [split_initial_iff compat j (joinState j p), splitState_joinState]

private theorem split_step_join_iff {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    (compat : FamilyCompatible A) (j : ι)
    (p q : S j × ((i : {k : ι // k ≠ j}) → S i.1))
    (ev : GeneralTimed.Event Act) :
    GeneralTimed.Step (product A compat) (joinState j p) ev (joinState j q) ↔
      GeneralTimed.Step
        (GeneralTimed.product (A j)
          (product (fun i : {k : ι // k ≠ j} => A i.1) (subFamilyCompatible compat j))
          (splitCompatible compat j))
        p ev q := by
  rw [split_step_iff compat j ev, splitState_joinState, splitState_joinState]

private theorem map_execution {S₁ S₂ Act : Type}
    {A₁ : GeneralTimed.Automaton S₁ Act} {A₂ : GeneralTimed.Automaton S₂ Act}
    (f : S₁ → S₂)
    (hstep : ∀ s ev t, GeneralTimed.Step A₁ s ev t → GeneralTimed.Step A₂ (f s) ev (f t))
    {s t : S₁} {events : List (GeneralTimed.Event Act)}
    (run : GeneralTimed.Execution A₁ s events t) :
    GeneralTimed.Execution A₂ (f s) events (f t) := by
  induction run with
  | nil _ => exact .nil _
  | @cons s mid _ ev _ step _ ih =>
    exact .cons (hstep s ev mid step) ih

private theorem map_hasFiniteTrace {S₁ S₂ Act : Type}
    {A₁ : GeneralTimed.Automaton S₁ Act} {A₂ : GeneralTimed.Automaton S₂ Act}
    (f : S₁ → S₂)
    (hrole : A₁.role = A₂.role)
    (hinit : ∀ s, A₁.initial s → A₂.initial (f s))
    (hstep : ∀ s ev t, GeneralTimed.Step A₁ s ev t → GeneralTimed.Step A₂ (f s) ev (f t))
    {obs : List (Act × Real) × Real}
    (h : HasFiniteTrace A₁ obs) :
    HasFiniteTrace A₂ obs := by
  obtain ⟨s, events, t, ⟨hi, exec⟩, hobs⟩ := h
  refine ⟨f s, events, f t, ⟨hinit s hi, map_execution f hstep exec⟩, ?_⟩
  rw [← hrole]
  exact hobs

private def mapLinkedUnitExecution {S₁ S₂ Act : Type}
    {A₁ : GeneralTimed.Automaton S₁ Act} {A₂ : GeneralTimed.Automaton S₂ Act}
    (f : S₁ → S₂)
    (hrole : A₁.role = A₂.role)
    (hinit : ∀ s, A₁.initial s → A₂.initial (f s))
    (hstep : ∀ s ev t, GeneralTimed.Step A₁ s ev t → GeneralTimed.Step A₂ (f s) ev (f t))
    (L : LinkedUnitExecution A₁) : LinkedUnitExecution A₂ where
  state n := f (L.state n)
  events := L.events
  initial := hinit (L.state 0) L.initial
  exec n := map_execution f hstep (L.exec n)
  endTime n := by
    rw [← hrole]
    exact L.endTime n
  strict n := by
    rw [← hrole]
    exact L.strict n

private theorem mapLinkedUnitExecution_trace {S₁ S₂ Act : Type}
    {A₁ : GeneralTimed.Automaton S₁ Act} {A₂ : GeneralTimed.Automaton S₂ Act}
    (f : S₁ → S₂)
    (hrole : A₁.role = A₂.role)
    (hinit : ∀ s, A₁.initial s → A₂.initial (f s))
    (hstep : ∀ s ev t, GeneralTimed.Step A₁ s ev t → GeneralTimed.Step A₂ (f s) ev (f t))
    (L : LinkedUnitExecution A₁) :
    (mapLinkedUnitExecution f hrole hinit hstep L).trace = L.trace := by
  funext n
  unfold LinkedUnitExecution.trace mapLinkedUnitExecution
  dsimp only
  rw [← hrole]

private theorem map_hasAdmissibleTrace {S₁ S₂ Act : Type}
    {A₁ : GeneralTimed.Automaton S₁ Act} {A₂ : GeneralTimed.Automaton S₂ Act}
    (f : S₁ → S₂)
    (hrole : A₁.role = A₂.role)
    (hinit : ∀ s, A₁.initial s → A₂.initial (f s))
    (hstep : ∀ s ev t, GeneralTimed.Step A₁ s ev t → GeneralTimed.Step A₂ (f s) ev (f t))
    {β : UnitTimedTrace Act}
    (h : HasAdmissibleTrace A₁ β) :
    HasAdmissibleTrace A₂ β := by
  rw [hasAdmissibleTrace_iff_hasLinkedAdmissibleTrace] at h ⊢
  obtain ⟨L, rfl⟩ := h
  exact ⟨mapLinkedUnitExecution f hrole hinit hstep L,
    mapLinkedUnitExecution_trace f hrole hinit hstep L⟩

private theorem transfer_split_hasFiniteTrace {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    (compat : FamilyCompatible A) (j : ι)
    {obs : List (Act × Real) × Real}
    (h : HasFiniteTrace
      (GeneralTimed.product (A j)
        (product (fun i : {k : ι // k ≠ j} => A i.1) (subFamilyCompatible compat j))
        (splitCompatible compat j)) obs) :
    HasFiniteTrace (product A compat) obs :=
  map_hasFiniteTrace (joinState j) (funext (split_role_eq compat j))
    (fun p hp => (split_initial_join_iff compat j p).mpr hp)
    (fun p ev q hstep => (split_step_join_iff compat j p q ev).mpr hstep)
    h

private theorem transfer_split_hasAdmissibleTrace {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    (compat : FamilyCompatible A) (j : ι)
    {β : UnitTimedTrace Act}
    (h : HasAdmissibleTrace
      (GeneralTimed.product (A j)
        (product (fun i : {k : ι // k ≠ j} => A i.1) (subFamilyCompatible compat j))
        (splitCompatible compat j)) β) :
    HasAdmissibleTrace (product A compat) β :=
  map_hasAdmissibleTrace (joinState j) (funext (split_role_eq compat j))
    (fun p hp => (split_initial_join_iff compat j p).mpr hp)
    (fun p ev q hstep => (split_step_join_iff compat j p q ev).mpr hstep)
    h

/-! ### Finite-Cover Induction for Finite and Admissible Pasting -/

private theorem hasFiniteTrace_family_of_cover :
    ∀ (n : Nat) {ι Act : Type} {S : ι → Type}
      {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
      (compat : FamilyCompatible A)
      (cover : List ι) (_hlen : cover.length ≤ n) (_hcover : ∀ i, i ∈ cover)
      (obs : List (Act × Real) × Real),
      0 ≤ obs.2 →
      TimedOrdered obs.1 →
      (∀ entry ∈ obs.1, GeneralTimed.visible (product A compat).role entry.1 = true) →
      (∀ i, HasFiniteTrace (A i) (projectObservation (A i) obs)) →
      HasFiniteTrace (product A compat) obs := by
  intro n
  induction n with
  | zero =>
    intro ι Act S A compat cover hlen hcover obs h0 _ hvis _
    cases cover with
    | nil =>
      exact hasFiniteTrace_empty compat (fun i => by cases hcover i) obs h0 hvis
    | cons _ _ =>
      simp only [List.length_cons] at hlen
      cases hlen
  | succ n ih =>
    intro ι Act S A compat cover hlen hcover obs h0 hord hvis hcomp
    cases cover with
    | nil =>
      exact hasFiniteTrace_empty compat (fun i => by cases hcover i) obs h0 hvis
    | cons j rest =>
      let subA : (i : {k : ι // k ≠ j}) → GeneralTimed.Automaton (S i.1) Act := fun i => A i.1
      let subCompat := subFamilyCompatible compat j
      let B := product subA subCompat
      let splitCompat := splitCompatible compat j
      have hrest_len : (restrictCover j rest).length ≤ n :=
        Nat.le_trans (restrictCover_length_le j rest) (Nat.le_of_succ_le_succ hlen)
      have hrest_cov : ∀ i : {k : ι // k ≠ j}, i ∈ restrictCover j rest :=
        mem_restrictCover_of_cons j hcover
      have hB : HasFiniteTrace B (projectObservation B obs) := by
        apply ih subCompat (restrictCover j rest) hrest_len hrest_cov (projectObservation B obs)
        · exact h0
        · exact List.Pairwise.filter _ hord
        · intro entry hmem
          exact (List.mem_filter.mp hmem).2
        · intro i
          have hcollapse :
              projectObservation (subA i) (projectObservation B obs) =
                projectObservation (subA i) obs :=
            projectObservation_subcomponent compat j i obs
          rw [hcollapse]
          exact hcomp i.1
      have hrole : (GeneralTimed.product (A j) B splitCompat).role = (product A compat).role :=
        funext (split_role_eq compat j)
      have hbin : HasFiniteTrace (GeneralTimed.product (A j) B splitCompat) obs := by
        apply (hasFiniteTrace_product_iff splitCompat obs).mpr
        refine ⟨hord, ?_, hcomp j, hB⟩
        intro entry hmem
        rw [hrole]
        exact hvis entry hmem
      exact transfer_split_hasFiniteTrace compat j hbin

private theorem hasAdmissibleTrace_family_of_cover :
    ∀ (n : Nat) {ι Act : Type} {S : ι → Type}
      {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
      (compat : FamilyCompatible A)
      (cover : List ι) (_hlen : cover.length ≤ n) (_hcover : ∀ i, i ∈ cover)
      (β : UnitTimedTrace Act),
      WellFormedUnitTrace (product A compat).role β →
      (∀ i, HasAdmissibleTrace (A i) (projectUnitTrace (A i).role β)) →
      HasAdmissibleTrace (product A compat) β := by
  intro n
  induction n with
  | zero =>
    intro ι Act S A compat cover hlen hcover β hwf _
    cases cover with
    | nil =>
      exact hasAdmissibleTrace_empty compat (fun i => by cases hcover i) β hwf
    | cons _ _ =>
      simp only [List.length_cons] at hlen
      cases hlen
  | succ n ih =>
    intro ι Act S A compat cover hlen hcover β hwf hcomp
    cases cover with
    | nil =>
      exact hasAdmissibleTrace_empty compat (fun i => by cases hcover i) β hwf
    | cons j rest =>
      let subA : (i : {k : ι // k ≠ j}) → GeneralTimed.Automaton (S i.1) Act := fun i => A i.1
      let subCompat := subFamilyCompatible compat j
      let B := product subA subCompat
      let splitCompat := splitCompatible compat j
      have hrest_len : (restrictCover j rest).length ≤ n :=
        Nat.le_trans (restrictCover_length_le j rest) (Nat.le_of_succ_le_succ hlen)
      have hrest_cov : ∀ i : {k : ι // k ≠ j}, i ∈ restrictCover j rest :=
        mem_restrictCover_of_cons j hcover
      have hB : HasAdmissibleTrace B (projectUnitTrace B.role β) := by
        apply ih subCompat (restrictCover j rest) hrest_len hrest_cov (projectUnitTrace B.role β)
        · exact projectUnitTrace_wellFormed (product A compat).role B.role hwf
        · intro i
          have hcollapse :
              projectUnitTrace (subA i).role (projectUnitTrace B.role β) =
                projectUnitTrace (subA i).role β :=
            projectUnitTrace_subcomponent compat j i β
          rw [hcollapse]
          exact hcomp i.1
      have hrole : (GeneralTimed.product (A j) B splitCompat).role = (product A compat).role :=
        funext (split_role_eq compat j)
      have hbin : HasAdmissibleTrace (GeneralTimed.product (A j) B splitCompat) β := by
        apply (hasAdmissibleTrace_product_iff splitCompat β).mpr
        refine ⟨?_, hcomp j, hB⟩
        rw [hrole]
        exact hwf
      exact transfer_split_hasAdmissibleTrace compat j hbin

/-! ### Public Finite-Family Compositionality Theorems -/

/-- Finite timed-trace compositionality for arbitrary finite compatible families of
general timed automata (Lynch, §23.2.3). -/
theorem hasFiniteTrace_family_iff {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    (compat : FamilyCompatible A) (obs : List (Act × Real) × Real) :
    HasFiniteTrace (product A compat) obs ↔
      0 ≤ obs.2 ∧ TimedOrdered obs.1 ∧
      (∀ entry ∈ obs.1, GeneralTimed.visible (product A compat).role entry.1 = true) ∧
      ∀ i, HasFiniteTrace (A i) (projectObservation (A i) obs) := by
  constructor
  · rintro ⟨s, events, t, ⟨hinit, exec⟩, hobs⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← hobs]
      exact observe_final_ge exec 0
    · rw [← hobs]
      exact GeneralTimedTrace.observe_timedOrdered exec 0
    · rw [← hobs]
      exact GeneralTimedTrace.observe_all_visible (product A compat).role 0 events
    · intro i
      refine ⟨s i, GeneralTimed.project (A i) events, t i,
        project_finiteRun compat i ⟨hinit, exec⟩, ?_⟩
      exact (observe_project_eq_projectObservation compat i 0 events).trans
        (congrArg (projectObservation (A i)) hobs)
  · rintro ⟨h0, hord, hvis, hcomp⟩
    obtain ⟨cover, hcover⟩ := compat.finite
    exact hasFiniteTrace_family_of_cover cover.length compat cover (Nat.le_refl _) hcover
      obs h0 hord hvis hcomp

/-- Admissible unit-interval timed-trace compositionality for arbitrary finite
compatible families of general timed automata (Lynch, §23.2.3). -/
theorem hasAdmissibleTrace_family_iff {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    (compat : FamilyCompatible A) (β : UnitTimedTrace Act) :
    HasAdmissibleTrace (product A compat) β ↔
      WellFormedUnitTrace (product A compat).role β ∧
      ∀ i, HasAdmissibleTrace (A i) (projectUnitTrace (A i).role β) := by
  constructor
  · intro h
    refine ⟨?_, fun i => hasAdmissibleTrace_project compat i h⟩
    obtain ⟨L, rfl⟩ := (hasAdmissibleTrace_iff_hasLinkedAdmissibleTrace β).mp h
    exact L.trace_wellFormed
  · rintro ⟨hwf, hcomp⟩
    obtain ⟨cover, hcover⟩ := compat.finite
    exact hasAdmissibleTrace_family_of_cover cover.length compat cover (Nat.le_refl _) hcover
      β hwf hcomp

/-! ### Explicit Finite-Family Execution-Path Pasting and Refinement -/

/-- Map the state component of every step in an explicit execution path. -/
private def mapPath {S₁ S₂ Act : Type} (f : S₁ → S₂)
    (steps : List (GeneralTimed.Event Act × S₁)) :
    List (GeneralTimed.Event Act × S₂) :=
  steps.map fun entry => (entry.1, f entry.2)

/-- Pointwise projection of a family-product execution path onto component `i`'s states,
retaining all events so absent actions are accounted for by `GeneralTimed.PathRefines`. -/
def projectPath {ι Act : Type} {S : ι → Type} (i : ι)
    (steps : List (GeneralTimed.Event Act × ((k : ι) → S k))) :
    List (GeneralTimed.Event Act × S i) :=
  mapPath (fun state => state i) steps

/-- Transport an explicit execution path along a state map preserving steps. -/
private theorem map_executionPath {S₁ S₂ Act : Type}
    {A₁ : GeneralTimed.Automaton S₁ Act} {A₂ : GeneralTimed.Automaton S₂ Act}
    (f : S₁ → S₂)
    (hstep : ∀ s ev t, GeneralTimed.Step A₁ s ev t → GeneralTimed.Step A₂ (f s) ev (f t))
    {s t : S₁} {steps : List (GeneralTimed.Event Act × S₁)}
    (path : GeneralTimed.ExecutionPath A₁ s steps t) :
    GeneralTimed.ExecutionPath A₂ (f s) (mapPath f steps) (f t) := by
  induction path with
  | nil _ => exact .nil _
  | @cons s mid _ ev _ step _ ih =>
    exact .cons (hstep s ev mid step) ih

private theorem pathEvents_mapPath {S₁ S₂ Act : Type} (f : S₁ → S₂)
    (steps : List (GeneralTimed.Event Act × S₁)) :
    GeneralTimed.pathEvents (mapPath f steps) = GeneralTimed.pathEvents steps := by
  induction steps with
  | nil => rfl
  | cons entry tail ih => exact congrArg (List.cons entry.1) ih

private theorem mapPath_comp {S₁ S₂ S₃ Act : Type} (g : S₂ → S₃) (f : S₁ → S₂)
    (steps : List (GeneralTimed.Event Act × S₁)) :
    mapPath g (mapPath f steps) = mapPath (fun s => g (f s)) steps := by
  induction steps with
  | nil => rfl
  | cons entry tail ih => exact congrArg (List.cons (entry.1, g (f entry.2))) ih

private theorem mapPath_congr {S₁ S₂ Act : Type} {f g : S₁ → S₂}
    (h : ∀ s, f s = g s) (steps : List (GeneralTimed.Event Act × S₁)) :
    mapPath f steps = mapPath g steps := by
  induction steps with
  | nil => rfl
  | cons entry tail ih =>
    change (entry.1, f entry.2) :: mapPath f tail = (entry.1, g entry.2) :: mapPath g tail
    rw [h entry.2, ih]

private theorem joinState_splitState {ι : Type} {S : ι → Type} (j : ι)
    (s : (i : ι) → S i) :
    joinState j (splitState j s) = s := by
  funext i
  by_cases h : j = i
  · cases h
    exact joinState_self j (splitState j s)
  · exact joinState_ne j (splitState j s) ⟨i, fun e => h e.symm⟩

private theorem pathRefines_act_inv {S Act : Type} {A : GeneralTimed.Automaton S Act}
    {s mid : S} {a : Act} {refinedTail orig : List (GeneralTimed.Event Act × S)}
    (h : GeneralTimed.PathRefines A s ((.act a, mid) :: refinedTail) orig) :
    (∃ origTail, orig = (.act a, mid) :: origTail ∧
      A.role a ≠ .absent ∧ GeneralTimed.PathRefines A mid refinedTail origTail) ∨
    (mid = s ∧ A.role a = .absent ∧ GeneralTimed.PathRefines A s refinedTail orig) := by
  cases h with
  | act hne htail => exact Or.inl ⟨_, rfl, hne, htail⟩
  | dropAbsent habs htail => exact Or.inr ⟨rfl, habs, htail⟩

private theorem pathRefines_wait_inv {S Act : Type} {A : GeneralTimed.Automaton S Act}
    {s mid : S} {d : Real} {refinedTail orig : List (GeneralTimed.Event Act × S)}
    (h : GeneralTimed.PathRefines A s ((.wait d, mid) :: refinedTail) orig) :
    (∃ origTail, orig = (.wait d, mid) :: origTail ∧
      0 < d ∧ GeneralTimed.PathRefines A mid refinedTail origTail) ∨
    (∃ dOrig t origTail, orig = (.wait dOrig, t) :: origTail ∧
      0 < d ∧ d < dOrig ∧
      GeneralTimed.PathRefines A mid refinedTail ((.wait (dOrig - d), t) :: origTail)) := by
  cases h with
  | waitExact hpos htail => exact Or.inl ⟨_, rfl, hpos, htail⟩
  | waitSplit hpos hlt htail => exact Or.inr ⟨_, _, _, rfl, hpos, hlt, htail⟩

private theorem pathRefines_map_trans {S_B S_C Act : Type}
    {B : GeneralTimed.Automaton S_B Act} {C : GeneralTimed.Automaton S_C Act}
    (f : S_B → S_C)
    (habs : ∀ a, B.role a = .absent → C.role a = .absent)
    {s : S_B} {refined mid : List (GeneralTimed.Event Act × S_B)}
    {orig : List (GeneralTimed.Event Act × S_C)}
    (h₁ : GeneralTimed.PathRefines B s refined mid)
    (h₂ : GeneralTimed.PathRefines C (f s) (mapPath f mid) orig) :
    GeneralTimed.PathRefines C (f s) (mapPath f refined) orig := by
  induction h₁ generalizing orig with
  | nil _ => exact h₂
  | @act s midS a refinedTail midTail _ _ ih =>
    change GeneralTimed.PathRefines C (f s) ((.act a, f midS) :: mapPath f midTail) orig at h₂
    rcases pathRefines_act_inv h₂ with
      ⟨origTail, rfl, hneC, h₂tail⟩ | ⟨hfeq, habsC, h₂tail⟩
    · exact GeneralTimed.PathRefines.act hneC (ih h₂tail)
    · have h₂' : GeneralTimed.PathRefines C (f midS) (mapPath f midTail) orig := by
        rw [hfeq]
        exact h₂tail
      have hrec : GeneralTimed.PathRefines C (f s) (mapPath f refinedTail) orig := by
        rw [← hfeq]
        exact ih h₂'
      change GeneralTimed.PathRefines C (f s) ((.act a, f midS) :: mapPath f refinedTail) orig
      rw [hfeq]
      exact GeneralTimed.PathRefines.dropAbsent habsC hrec
  | @dropAbsent s a refinedTail mid habsB _ ih =>
    exact GeneralTimed.PathRefines.dropAbsent (habs a habsB) (ih h₂)
  | @waitExact s midS d refinedTail midTail _ _ ih =>
    change GeneralTimed.PathRefines C (f s) ((.wait d, f midS) :: mapPath f midTail) orig at h₂
    rcases pathRefines_wait_inv h₂ with
      ⟨origTail, rfl, hposC, h₂tail⟩ | ⟨dOrig, tOrig, origTail, rfl, hposC, hltC, h₂tail⟩
    · exact GeneralTimed.PathRefines.waitExact hposC (ih h₂tail)
    · exact GeneralTimed.PathRefines.waitSplit hposC hltC (ih h₂tail)
  | @waitSplit s midS tB d₁ d refinedTail midTail hpos₁ hlt₁ _ ih =>
    change GeneralTimed.PathRefines C (f s) ((.wait d, f tB) :: mapPath f midTail) orig at h₂
    rcases pathRefines_wait_inv h₂ with
      ⟨origTail, rfl, _, h₂tail⟩ | ⟨dOrig, tOrig, origTail, rfl, _, hltd, h₂tail⟩
    · refine GeneralTimed.PathRefines.waitSplit hpos₁ hlt₁ (ih ?_)
      change GeneralTimed.PathRefines C (f midS)
        ((.wait (d - d₁), f tB) :: mapPath f midTail)
        ((.wait (d - d₁), f tB) :: origTail)
      exact GeneralTimed.PathRefines.waitExact (by linarith) h₂tail
    · refine GeneralTimed.PathRefines.waitSplit hpos₁ (by linarith) (ih ?_)
      change GeneralTimed.PathRefines C (f midS)
        ((.wait (d - d₁), f tB) :: mapPath f midTail)
        ((.wait (dOrig - d₁), tOrig) :: origTail)
      refine GeneralTimed.PathRefines.waitSplit (by linarith) (by linarith) ?_
      rw [show (dOrig - d₁) - (d - d₁) = dOrig - d by linarith]
      exact h₂tail

private theorem paste_timed_execution_path_empty {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    (compat : FamilyCompatible A) (hempty : ι → False)
    (s t : (i : ι) → S i)
    (localSteps : (i : ι) → List (GeneralTimed.Event Act × S i))
    (now : Real) (obs : List (Act × Real) × Real)
    (hge : now ≤ obs.2)
    (hvis : ∀ entry ∈ obs.1, GeneralTimed.visible (product A compat).role entry.1 = true) :
    ∃ steps : List (GeneralTimed.Event Act × ((k : ι) → S k)),
      GeneralTimed.ExecutionPath (product A compat) s steps t ∧
      GeneralTimed.observe (product A compat).role now (GeneralTimed.pathEvents steps) = obs ∧
      ∀ i, GeneralTimed.PathRefines (A i) (s i) (projectPath i steps) (localSteps i) := by
  have hts : t = s := funext fun i => (hempty i).elim
  subst t
  have hnil : obs.1 = [] := trace_nil_of_empty compat hempty hvis
  by_cases hpos : now < obs.2
  · refine ⟨[(.wait (obs.2 - now), s)], ?_, ?_, fun i => (hempty i).elim⟩
    · exact GeneralTimed.ExecutionPath.cons
        ⟨by linarith, fun i => (hempty i).elim⟩
        (GeneralTimed.ExecutionPath.nil s)
    · apply Prod.ext
      · exact hnil.symm
      · change now + (obs.2 - now) = obs.2
        linarith
  · refine ⟨[], GeneralTimed.ExecutionPath.nil s, ?_, fun i => (hempty i).elim⟩
    apply Prod.ext
    · exact hnil.symm
    · change now = obs.2
      linarith

private theorem paste_timed_execution_path_family_of_cover :
    ∀ (n : Nat) {ι Act : Type} {S : ι → Type}
      {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
      (compat : FamilyCompatible A)
      (cover : List ι) (_hlen : cover.length ≤ n) (_hcover : ∀ i, i ∈ cover)
      (s t : (i : ι) → S i)
      (localSteps : (i : ι) → List (GeneralTimed.Event Act × S i))
      (_paths : ∀ i, GeneralTimed.ExecutionPath (A i) (s i) (localSteps i) (t i))
      (now : Real) (obs : List (Act × Real) × Real),
      now ≤ obs.2 →
      TimedOrdered obs.1 →
      (∀ entry ∈ obs.1, GeneralTimed.visible (product A compat).role entry.1 = true) →
      (∀ i, projectObservation (A i) obs =
        GeneralTimed.observe (A i).role now (GeneralTimed.pathEvents (localSteps i))) →
      ∃ steps : List (GeneralTimed.Event Act × ((k : ι) → S k)),
        GeneralTimed.ExecutionPath (product A compat) s steps t ∧
        GeneralTimed.observe (product A compat).role now (GeneralTimed.pathEvents steps) = obs ∧
        ∀ i, GeneralTimed.PathRefines (A i) (s i) (projectPath i steps) (localSteps i) := by
  intro n
  induction n with
  | zero =>
    intro ι Act S A compat cover hlen hcover s t localSteps _ now obs hge _ hvis _
    cases cover with
    | nil =>
      exact paste_timed_execution_path_empty compat (fun i => by cases hcover i)
        s t localSteps now obs hge hvis
    | cons _ _ =>
      simp only [List.length_cons] at hlen
      cases hlen
  | succ n ih =>
    intro ι Act S A compat cover hlen hcover s t localSteps paths now obs hge hord hvis hcomp
    cases cover with
    | nil =>
      exact paste_timed_execution_path_empty compat (fun i => by cases hcover i)
        s t localSteps now obs hge hvis
    | cons j rest =>
      let subA : (i : {k : ι // k ≠ j}) → GeneralTimed.Automaton (S i.1) Act := fun i => A i.1
      let subCompat := subFamilyCompatible compat j
      let B := product subA subCompat
      let splitCompat := splitCompatible compat j
      have hrest_len : (restrictCover j rest).length ≤ n :=
        Nat.le_trans (restrictCover_length_le j rest) (Nat.le_of_succ_le_succ hlen)
      have hrest_cov : ∀ i : {k : ι // k ≠ j}, i ∈ restrictCover j rest :=
        mem_restrictCover_of_cons j hcover
      have hsub :
          ∃ subSteps : List (GeneralTimed.Event Act × ((k : {m : ι // m ≠ j}) → S k.1)),
            GeneralTimed.ExecutionPath B (fun i => s i.1) subSteps (fun i => t i.1) ∧
            GeneralTimed.observe B.role now (GeneralTimed.pathEvents subSteps) =
              projectObservation B obs ∧
            ∀ i : {k : ι // k ≠ j},
              GeneralTimed.PathRefines (subA i) (s i.1) (projectPath i subSteps)
                (localSteps i.1) := by
        apply ih subCompat (restrictCover j rest) hrest_len hrest_cov
          (fun i => s i.1) (fun i => t i.1) (fun i => localSteps i.1) (fun i => paths i.1)
          now (projectObservation B obs)
        · exact hge
        · exact List.Pairwise.filter _ hord
        · intro entry hmem
          exact (List.mem_filter.mp hmem).2
        · intro i
          have hcollapse :
              projectObservation (subA i) (projectObservation B obs) =
                projectObservation (subA i) obs :=
            projectObservation_subcomponent compat j i obs
          rw [hcollapse]
          exact hcomp i.1
      obtain ⟨subSteps, subPath, subObs, subRef⟩ := hsub
      have hrole : (GeneralTimed.product (A j) B splitCompat).role = (product A compat).role :=
        funext (split_role_eq compat j)
      have hvis_bin : ∀ entry ∈ obs.1,
          GeneralTimed.visible (GeneralTimed.product (A j) B splitCompat).role entry.1 = true := by
        intro entry hmem
        rw [hrole]
        exact hvis entry hmem
      have hfin_j :
          (GeneralTimed.observe (A j).role now (GeneralTimed.pathEvents (localSteps j))).2 = obs.2 :=
        (congrArg Prod.snd (hcomp j)).symm
      have hfin_B :
          (GeneralTimed.observe B.role now (GeneralTimed.pathEvents subSteps)).2 = obs.2 := by
        have h := congrArg Prod.snd subObs
        exact h
      obtain ⟨binSteps, binPath, binObs, binRefL, binRefR⟩ :=
        GeneralTimedTrace.paste_timed_execution_path splitCompat (paths j) subPath now obs.1
          hord hvis_bin
          (congrArg Prod.fst (hcomp j))
          (congrArg Prod.fst subObs).symm
          (hfin_j.trans hfin_B.symm)
      refine ⟨mapPath (joinState j) binSteps, ?_, ?_, ?_⟩
      · have hm : GeneralTimed.ExecutionPath (product A compat)
            (joinState j (splitState j s)) (mapPath (joinState j) binSteps)
            (joinState j (splitState j t)) :=
          map_executionPath (joinState j)
            (fun p ev q hstep => (split_step_join_iff compat j p q ev).mpr hstep) binPath
        rwa [joinState_splitState j s, joinState_splitState j t] at hm
      · rw [pathEvents_mapPath, ← hrole, binObs, hfin_j]
      · intro i
        by_cases hij : j = i
        · cases hij
          have heq : projectPath j (mapPath (joinState j) binSteps) =
              GeneralTimed.projectPathLeft binSteps := by
            change mapPath (fun x => x j) (mapPath (joinState j) binSteps) =
              mapPath Prod.fst binSteps
            rw [mapPath_comp]
            exact mapPath_congr (fun p => joinState_self j p) binSteps
          rw [heq]
          exact binRefL
        · let i' : {k : ι // k ≠ j} := ⟨i, fun e => hij e.symm⟩
          have heq : projectPath i (mapPath (joinState j) binSteps) =
              mapPath (fun x : (k : {m : ι // m ≠ j}) → S k.1 => x i')
                (GeneralTimed.projectPathRight binSteps) := by
            change mapPath (fun x => x i) (mapPath (joinState j) binSteps) =
              mapPath (fun x => x i') (mapPath Prod.snd binSteps)
            rw [mapPath_comp, mapPath_comp]
            exact mapPath_congr (fun p => joinState_ne j p i') binSteps
          rw [heq]
          exact pathRefines_map_trans
            (fun x : (k : {m : ι // m ≠ j}) → S k.1 => x i')
            (fun a hB => (familyRole_absent_iff subA a).mp hB i')
            binRefR (subRef i')

/-- Finite-family timed execution-path pasting for arbitrary finite compatible families
of general timed automata: given explicit component execution paths between specified
start and terminal states whose observations at common start time `now` match the
component projections of an ordered, product-visible common observation `obs` with
`now ≤ obs.2`, there exists an explicit family-product execution path between the
exact product endpoints with observation `obs` whose pointwise state projection onto
every component `i` refines the prescribed local path `localSteps i`. -/
theorem paste_timed_execution_path_family {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    (compat : FamilyCompatible A)
    {s t : (i : ι) → S i}
    {localSteps : (i : ι) → List (GeneralTimed.Event Act × S i)}
    (paths : ∀ i, GeneralTimed.ExecutionPath (A i) (s i) (localSteps i) (t i))
    (now : Real) (obs : List (Act × Real) × Real)
    (hge : now ≤ obs.2)
    (hord : TimedOrdered obs.1)
    (hvis : ∀ entry ∈ obs.1,
      GeneralTimed.visible (product A compat).role entry.1 = true)
    (hcomp : ∀ i, projectObservation (A i) obs =
      GeneralTimed.observe (A i).role now (GeneralTimed.pathEvents (localSteps i))) :
    ∃ steps : List (GeneralTimed.Event Act × ((k : ι) → S k)),
      GeneralTimed.ExecutionPath (product A compat) s steps t ∧
      GeneralTimed.observe (product A compat).role now (GeneralTimed.pathEvents steps) = obs ∧
      ∀ i, GeneralTimed.PathRefines (A i) (s i) (projectPath i steps) (localSteps i) := by
  obtain ⟨cover, hcover⟩ := compat.finite
  exact paste_timed_execution_path_family_of_cover cover.length compat cover
    (Nat.le_refl _) hcover s t localSteps paths now obs hge hord hvis hcomp

/-- Corollary of `paste_timed_execution_path_family` for initial finite execution paths. -/
theorem paste_finite_run_path_family {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    (compat : FamilyCompatible A)
    {s t : (i : ι) → S i}
    {localSteps : (i : ι) → List (GeneralTimed.Event Act × S i)}
    (runs : ∀ i, GeneralTimed.FiniteRunPath (A i) (s i) (localSteps i) (t i))
    (now : Real) (obs : List (Act × Real) × Real)
    (hge : now ≤ obs.2)
    (hord : TimedOrdered obs.1)
    (hvis : ∀ entry ∈ obs.1,
      GeneralTimed.visible (product A compat).role entry.1 = true)
    (hcomp : ∀ i, projectObservation (A i) obs =
      GeneralTimed.observe (A i).role now (GeneralTimed.pathEvents (localSteps i))) :
    ∃ steps : List (GeneralTimed.Event Act × ((k : ι) → S k)),
      GeneralTimed.FiniteRunPath (product A compat) s steps t ∧
      GeneralTimed.observe (product A compat).role now (GeneralTimed.pathEvents steps) = obs ∧
      ∀ i, GeneralTimed.PathRefines (A i) (s i) (projectPath i steps) (localSteps i) := by
  obtain ⟨steps, path, hobs, href⟩ :=
    paste_timed_execution_path_family compat (fun i => (runs i).2) now obs hge hord hvis hcomp
  exact ⟨steps, ⟨fun i => (runs i).1, path⟩, hobs, href⟩

/-! ### Admissible Execution-Level Pasting for Finite Compatible Families -/

private theorem pasteLinkedPathFamily_step {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    (compat : FamilyCompatible A)
    (β : UnitTimedTrace Act)
    (hwf : WellFormedUnitTrace (product A compat).role β)
    (L : (i : ι) → LinkedUnitPath (A i))
    (hcomp : ∀ i, (L i).trace = projectUnitTrace (A i).role β)
    (n : Nat) :
    ∃ steps : List (GeneralTimed.Event Act × ((k : ι) → S k)),
      GeneralTimed.ExecutionPath (product A compat)
        (fun i => (L i).state n) steps (fun i => (L i).state (n + 1)) ∧
      GeneralTimed.observe (product A compat).role (n : Real)
          (GeneralTimed.pathEvents steps) =
        (β n, ((n + 1 : Nat) : Real)) ∧
      ∀ i, GeneralTimed.PathRefines (A i) ((L i).state n)
        (projectPath i steps) ((L i).steps n) := by
  apply paste_timed_execution_path_family compat (fun i => (L i).path n) (n : Real)
    (β n, ((n + 1 : Nat) : Real))
    (Nat.cast_le.mpr (Nat.le_succ n) : (n : Real) ≤ ((n + 1 : Nat) : Real))
    (hwf n).1 (hwf n).2.1
  intro i
  apply Prod.ext
  · exact (congrFun (hcomp i) n).symm
  · exact ((L i).endTime n).symm

/-- Paste a compatible finite family of explicit unit-linked execution paths into a
single coherent explicit unit-linked product path realizing `β` and refining every
component path on each unit interval. -/
noncomputable def pasteLinkedPathFamily {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    (compat : FamilyCompatible A)
    (β : UnitTimedTrace Act)
    (hwf : WellFormedUnitTrace (product A compat).role β)
    (L : (i : ι) → LinkedUnitPath (A i))
    (hcomp : ∀ i, (L i).trace = projectUnitTrace (A i).role β) :
    LinkedUnitPath (product A compat) where
  state n i := (L i).state n
  steps n := Classical.choose (pasteLinkedPathFamily_step compat β hwf L hcomp n)
  initial i := (L i).initial
  path n := (Classical.choose_spec (pasteLinkedPathFamily_step compat β hwf L hcomp n)).1
  endTime n :=
    congrArg Prod.snd
      (Classical.choose_spec (pasteLinkedPathFamily_step compat β hwf L hcomp n)).2.1
  strict n entry hmem := by
    have hfst := congrArg Prod.fst
      (Classical.choose_spec (pasteLinkedPathFamily_step compat β hwf L hcomp n)).2.1
    rw [hfst] at hmem
    exact ((hwf n).2.2 entry hmem).2

theorem pasteLinkedPathFamily_observe {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    (compat : FamilyCompatible A)
    (β : UnitTimedTrace Act)
    (hwf : WellFormedUnitTrace (product A compat).role β)
    (L : (i : ι) → LinkedUnitPath (A i))
    (hcomp : ∀ i, (L i).trace = projectUnitTrace (A i).role β)
    (n : Nat) :
    GeneralTimed.observe (product A compat).role (n : Real)
        (GeneralTimed.pathEvents ((pasteLinkedPathFamily compat β hwf L hcomp).steps n)) =
      (β n, ((n + 1 : Nat) : Real)) :=
  (Classical.choose_spec (pasteLinkedPathFamily_step compat β hwf L hcomp n)).2.1

theorem pasteLinkedPathFamily_trace {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    (compat : FamilyCompatible A)
    (β : UnitTimedTrace Act)
    (hwf : WellFormedUnitTrace (product A compat).role β)
    (L : (i : ι) → LinkedUnitPath (A i))
    (hcomp : ∀ i, (L i).trace = projectUnitTrace (A i).role β) :
    (pasteLinkedPathFamily compat β hwf L hcomp).trace = β := by
  funext n
  exact congrArg Prod.fst (pasteLinkedPathFamily_observe compat β hwf L hcomp n)

theorem pasteLinkedPathFamily_refines {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    (compat : FamilyCompatible A)
    (β : UnitTimedTrace Act)
    (hwf : WellFormedUnitTrace (product A compat).role β)
    (L : (i : ι) → LinkedUnitPath (A i))
    (hcomp : ∀ i, (L i).trace = projectUnitTrace (A i).role β)
    (n : Nat) (i : ι) :
    GeneralTimed.PathRefines (A i) ((L i).state n)
      (projectPath i ((pasteLinkedPathFamily compat β hwf L hcomp).steps n))
      ((L i).steps n) :=
  (Classical.choose_spec (pasteLinkedPathFamily_step compat β hwf L hcomp n)).2.2 i

/-- Execution-level pasting witness for a compatible finite family of general timed
automata: packages a single admissible product `InfiniteRun`, its coherent explicit
unit-linked path decomposition, and per-component `PathRefines` / `SourceWalk`
certificates linking every unit slice back to the prescribed component runs `r i`. -/
structure AdmissibleExecutionPasting {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    (compat : FamilyCompatible A)
    (r : (i : ι) → GeneralTimed.InfiniteRun (A i))
    (β : UnitTimedTrace Act) where
  /-- The single pasted family-product execution. -/
  run : GeneralTimed.InfiniteRun (product A compat)
  /-- Actual time divergence of the pasted product execution. -/
  admissible : run.Admissible
  /-- Coherent explicit unit-linked product path decomposition. -/
  linked : LinkedUnitPath (product A compat)
  /-- Normalized explicit local path of component `i` on unit interval `[n, n + 1)`. -/
  localSteps : (i : ι) → Nat → List (GeneralTimed.Event Act × S i)
  /-- Source-run cursor coordinates `(stepIdx, residualWait)` of component `i` at integer time `n`. -/
  pos : (i : ι) → Nat → Nat × Option Real
  /-- Start state equals the exact original initial state vector. -/
  init_state : run.state 0 = fun i => (r i).state 0
  /-- The single admissible product execution realizes `β`. -/
  unitTrace_eq : runUnitTrace run admissible = β
  /-- Exact product observation on every unit interval `[n, n + 1)`. -/
  unit_observe : ∀ n : Nat,
    GeneralTimed.observe (product A compat).role (n : Real)
        (GeneralTimed.pathEvents (linked.steps n)) =
      (β n, ((n + 1 : Nat) : Real))
  /-- Unit segment boundaries partition the flattened execution with positive lengths. -/
  seg_start_zero : Flattening.segmentStart linked 0 = 0
  seg_len_pos : ∀ n : Nat, 0 < (linked.steps n).length
  seg_start_succ : ∀ n : Nat,
    Flattening.segmentStart linked (n + 1) =
      Flattening.segmentStart linked n + (linked.steps n).length
  /-- Exact elapsed time at every unit segment boundary in `run`. -/
  seg_elapsed : ∀ n : Nat,
    GeneralTimed.elapsed run.event (Flattening.segmentStart linked n) = (n : Real)
  /-- Exact product state equality at every unit segment boundary. -/
  seg_state : ∀ n : Nat,
    run.state (Flattening.segmentStart linked n) = linked.state n
  /-- Exact state-and-event slice correspondence between `run` and `linked.steps n`. -/
  seg_slicePath : ∀ n : Nat,
    slicePath run (Flattening.segmentStart linked n) (linked.steps n).length =
      linked.steps n
  /-- Every component's source-cursor sequence starts aligned at step `0`. -/
  pos_zero : ∀ i : ι, pos i 0 = (0, none)
  /-- Component source-cursor indices are cofinal in each prescribed run `r i`. -/
  pos_cofinal : ∀ i : ι, ∀ k : Nat, ∃ n : Nat, k < (pos i n).1
  /-- Component source-cursor indices bracket integer time `n`. -/
  pos_elapsed_bounds : ∀ i : ι, ∀ n : Nat,
    GeneralTimed.elapsed (r i).event (pos i n).1 ≤ (n : Real) ∧
    (n : Real) ≤ GeneralTimed.elapsed (r i).event ((pos i n).1 + 1)
  /-- Each normalized local unit path is an exact `SourceWalk` of `r i` between the
  projected unit-boundary states of `run`. -/
  source_walk : ∀ i : ι, ∀ n : Nat,
    Normalization.SourceWalk (r i)
      (pos i n) (run.state (Flattening.segmentStart linked n) i)
      (localSteps i n)
      (pos i (n + 1)) (run.state (Flattening.segmentStart linked (n + 1)) i)
  /-- On every unit interval, the pointwise state projection of `run`'s actual unit
  slice onto component `i` refines `localSteps i n`. -/
  path_refines : ∀ i : ι, ∀ n : Nat,
    GeneralTimed.PathRefines (A i)
      (run.state (Flattening.segmentStart linked n) i)
      (projectPath i (slicePath run (Flattening.segmentStart linked n) (linked.steps n).length))
      (localSteps i n)

/-- Construct an explicit admissible execution-level pasting witness for a compatible
finite family of general timed automata from prescribed admissible runs `r i` and a
matching well-formed product unit-interval trace `β`. -/
noncomputable def pasteAdmissibleExecutionFamily {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    (compat : FamilyCompatible A)
    (r : (i : ι) → GeneralTimed.InfiniteRun (A i))
    (hr : ∀ i, (r i).Admissible)
    (β : UnitTimedTrace Act)
    (hwf : WellFormedUnitTrace (product A compat).role β)
    (hcomp : ∀ i, projectUnitTrace (A i).role β = runUnitTrace (r i) (hr i)) :
    AdmissibleExecutionPasting compat r β :=
  let Lcomp : (i : ι) → LinkedUnitPath (A i) :=
    fun i => Normalization.normalizeRunPath (r i) (hr i)
  let hLcomp : ∀ i, (Lcomp i).trace = projectUnitTrace (A i).role β := fun i => by
    rw [Normalization.normalizeRunPath_trace (r i) (hr i), ← hcomp i]
  let Lprod : LinkedUnitPath (product A compat) :=
    pasteLinkedPathFamily compat β hwf Lcomp hLcomp
  { run := Flattening.flattenLinkedPath Lprod
    admissible := Flattening.flattenLinkedPath_admissible Lprod
    linked := Lprod
    localSteps := fun i n => (Lcomp i).steps n
    pos := fun i n => (Normalization.cursorSeq (r i) (hr i) n).pos
    init_state := rfl
    unitTrace_eq :=
      (Flattening.flattenLinkedPath_unitTrace Lprod).trans
        (pasteLinkedPathFamily_trace compat β hwf Lcomp hLcomp)
    unit_observe := fun n => pasteLinkedPathFamily_observe compat β hwf Lcomp hLcomp n
    seg_start_zero := Flattening.segmentStart_zero Lprod
    seg_len_pos := Flattening.linkedPath_len_pos Lprod
    seg_start_succ := Flattening.segmentStart_succ Lprod
    seg_elapsed := Flattening.flattenLinkedPath_elapsed_segmentStart Lprod
    seg_state := Flattening.flattenLinkedPath_state_segmentStart Lprod
    seg_slicePath := Flattening.flattenLinkedPath_slicePath_full Lprod
    pos_zero := fun i => Normalization.cursorSeq_pos_zero (r i) (hr i)
    pos_cofinal := fun i k => Normalization.cursorSeq_cofinal (r i) (hr i) k
    pos_elapsed_bounds := fun i n => by
      rw [Normalization.RunCursor.pos_fst]
      exact ⟨(Normalization.cursorSeq (r i) (hr i) n).elapsed_le,
        (Normalization.cursorSeq (r i) (hr i) n).le_elapsed_succ⟩
    source_walk := fun i n => by
      rw [Flattening.flattenLinkedPath_state_segmentStart Lprod n,
          Flattening.flattenLinkedPath_state_segmentStart Lprod (n + 1)]
      exact Normalization.normalizeRunPath_sourceWalk (r i) (hr i) n
    path_refines := fun i n => by
      rw [Flattening.flattenLinkedPath_state_segmentStart Lprod n,
          Flattening.flattenLinkedPath_slicePath_full Lprod n]
      exact pasteLinkedPathFamily_refines compat β hwf Lcomp hLcomp n i }

/-- Admissible execution-level pasting for arbitrary finite compatible families of
general timed automata: given prescribed admissible component runs `r i` and a
well-formed product unit-interval trace `β` whose component projections match
`runUnitTrace (r i) (hr i)`, there exists a single admissible family-product
`InfiniteRun` realizing `β` together with a coherent explicit unit-linked path
decomposition whose per-unit state-bearing slices refine exact `SourceWalk`
normalizations of every `r i` (preserving internal actions and state boundaries). -/
theorem paste_admissible_execution_family {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    (compat : FamilyCompatible A)
    (r : (i : ι) → GeneralTimed.InfiniteRun (A i))
    (hr : ∀ i, (r i).Admissible)
    (β : UnitTimedTrace Act)
    (hwf : WellFormedUnitTrace (product A compat).role β)
    (hcomp : ∀ i, projectUnitTrace (A i).role β = runUnitTrace (r i) (hr i)) :
    Nonempty (AdmissibleExecutionPasting compat r β) :=
  ⟨pasteAdmissibleExecutionFamily compat r hr β hwf hcomp⟩

end DistributedAlgorithms.IOA.GeneralTimedFamily
