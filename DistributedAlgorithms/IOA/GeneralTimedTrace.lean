import DistributedAlgorithms.IOA.GeneralTimedExecution

namespace DistributedAlgorithms.IOA.GeneralTimedTrace

/-- Filter a list of timestamped visible action occurrences by visibility under `role`. -/
def projectTimedTrace {Act : Type} (role : Act → Role)
    (tr : List (Act × Real)) : List (Act × Real) :=
  tr.filter fun entry => GeneralTimed.visible role entry.1

/-- Project a timestamped observation onto component `A` by filtering on `visible A.role`
and preserving the final time. -/
def projectObservation {S Act : Type} (A : GeneralTimed.Automaton S Act)
    (obs : List (Act × Real) × Real) : List (Act × Real) × Real :=
  (projectTimedTrace A.role obs.1, obs.2)

/-- Timestamps along a timed trace are nondecreasing. -/
def TimedOrdered {Act : Type} (tr : List (Act × Real)) : Prop :=
  List.Pairwise (fun x y => x.2 ≤ y.2) tr

/-- A timestamped observation realized by some finite run of `A` starting at time `0`. -/
def HasFiniteTrace {S Act : Type} (A : GeneralTimed.Automaton S Act)
    (obs : List (Act × Real) × Real) : Prop :=
  ∃ s events t,
    GeneralTimed.FiniteRun A s events t ∧
    GeneralTimed.observe A.role 0 events = obs

private theorem observe_act_true {Act : Type} (role : Act → Role) (now : Real) (a : Act)
    (tail : List (GeneralTimed.Event Act)) (h : GeneralTimed.visible role a = true) :
    GeneralTimed.observe role now (.act a :: tail) =
      ((a, now) :: (GeneralTimed.observe role now tail).1,
        (GeneralTimed.observe role now tail).2) := by
  simp [GeneralTimed.observe, h]

private theorem observe_act_false {Act : Type} (role : Act → Role) (now : Real) (a : Act)
    (tail : List (GeneralTimed.Event Act)) (h : GeneralTimed.visible role a = false) :
    GeneralTimed.observe role now (.act a :: tail) = GeneralTimed.observe role now tail := by
  rcases hrest : GeneralTimed.observe role now tail with ⟨tr, fin⟩
  simp [GeneralTimed.observe, h, hrest]

private theorem projectTimedTrace_cons_true {Act : Type} (role : Act → Role)
    (entry : Act × Real) (tail : List (Act × Real))
    (h : GeneralTimed.visible role entry.1 = true) :
    projectTimedTrace role (entry :: tail) = entry :: projectTimedTrace role tail := by
  simp [projectTimedTrace, h]

private theorem projectTimedTrace_cons_false {Act : Type} (role : Act → Role)
    (entry : Act × Real) (tail : List (Act × Real))
    (h : GeneralTimed.visible role entry.1 = false) :
    projectTimedTrace role (entry :: tail) = projectTimedTrace role tail := by
  simp [projectTimedTrace, h]

private theorem mem_of_mem_projectTimedTrace {Act : Type} {role : Act → Role}
    {tr : List (Act × Real)} {entry : Act × Real}
    (h : entry ∈ projectTimedTrace role tr) :
    entry ∈ tr := by
  induction tr with
  | nil => cases h
  | cons head tail ih =>
    cases hv : GeneralTimed.visible role head.1
    · rw [projectTimedTrace_cons_false role head tail hv] at h
      exact List.mem_cons_of_mem _ (ih h)
    · rw [projectTimedTrace_cons_true role head tail hv] at h
      cases h with
      | head => exact List.mem_cons_self
      | tail _ h' => exact List.mem_cons_of_mem _ (ih h')

private theorem visible_product {S T Act : Type}
    {A : GeneralTimed.Automaton S Act} {B : GeneralTimed.Automaton T Act}
    (compat : GeneralTimed.Compatible A B) (a : Act) :
    GeneralTimed.visible (GeneralTimed.product A B compat).role a =
      (GeneralTimed.visible A.role a || GeneralTimed.visible B.role a) := by
  have hc := compat a
  cases hA : A.role a <;> cases hB : B.role a <;>
    simp [GeneralTimed.product, GeneralTimed.visible, combinedRole, hA, hB] at hc ⊢

private theorem not_absent_of_visible {Act : Type} {role : Act → Role} {a : Act}
    (h : GeneralTimed.visible role a = true) : role a ≠ .absent := by
  cases ha : role a <;> simp [GeneralTimed.visible, ha] at h ⊢

private theorem absent_left_of_product_visible_not_left {S T Act : Type}
    {A : GeneralTimed.Automaton S Act} {B : GeneralTimed.Automaton T Act}
    (compat : GeneralTimed.Compatible A B) {a : Act}
    (hP : GeneralTimed.visible (GeneralTimed.product A B compat).role a = true)
    (hA0 : GeneralTimed.visible A.role a = false) :
    A.role a = .absent := by
  have hc := compat a
  cases hA : A.role a <;> cases hB : B.role a <;>
    simp [GeneralTimed.product, GeneralTimed.visible, combinedRole, hA, hB] at hc hP hA0 ⊢

private theorem absent_right_of_product_visible_not_right {S T Act : Type}
    {A : GeneralTimed.Automaton S Act} {B : GeneralTimed.Automaton T Act}
    (compat : GeneralTimed.Compatible A B) {a : Act}
    (hP : GeneralTimed.visible (GeneralTimed.product A B compat).role a = true)
    (hB0 : GeneralTimed.visible B.role a = false) :
    B.role a = .absent := by
  have hc := compat a
  cases hA : A.role a <;> cases hB : B.role a <;>
    simp [GeneralTimed.product, GeneralTimed.visible, combinedRole, hA, hB] at hc hP hB0 ⊢

private theorem hidden_left_compat {S T Act : Type}
    {A : GeneralTimed.Automaton S Act} {B : GeneralTimed.Automaton T Act}
    (compat : GeneralTimed.Compatible A B) {a : Act}
    (hNe : A.role a ≠ .absent) (hHid : GeneralTimed.visible A.role a = false) :
    B.role a = .absent ∧
    (GeneralTimed.product A B compat).role a ≠ .absent ∧
    GeneralTimed.visible (GeneralTimed.product A B compat).role a = false := by
  have hc := compat a
  cases hA : A.role a <;> cases hB : B.role a <;>
    simp [GeneralTimed.product, GeneralTimed.visible, combinedRole, hA, hB] at hc hNe hHid ⊢

private theorem hidden_right_compat {S T Act : Type}
    {A : GeneralTimed.Automaton S Act} {B : GeneralTimed.Automaton T Act}
    (compat : GeneralTimed.Compatible A B) {a : Act}
    (hNe : B.role a ≠ .absent) (hHid : GeneralTimed.visible B.role a = false) :
    A.role a = .absent ∧
    (GeneralTimed.product A B compat).role a ≠ .absent ∧
    GeneralTimed.visible (GeneralTimed.product A B compat).role a = false := by
  have hc := compat a
  cases hA : A.role a <;> cases hB : B.role a <;>
    simp [GeneralTimed.product, GeneralTimed.visible, combinedRole, hA, hB] at hc hNe hHid ⊢

private theorem projectObservation_observe {S Act : Type}
    (A : GeneralTimed.Automaton S Act) (role : Act → Role)
    (included : ∀ a, GeneralTimed.visible A.role a = true →
      GeneralTimed.visible role a = true)
    (now : Real) (events : List (GeneralTimed.Event Act)) :
    projectObservation A (GeneralTimed.observe role now events) =
      GeneralTimed.observe A.role now events := by
  induction events generalizing now with
  | nil => rfl
  | cons event tail ih =>
    cases event with
    | wait d => exact ih (now + d)
    | act a =>
      have hih := ih now
      have hfst := congrArg Prod.fst hih
      have hsnd := congrArg Prod.snd hih
      cases hA : GeneralTimed.visible A.role a
      · cases hP : GeneralTimed.visible role a
        · rw [observe_act_false _ now a tail hP, observe_act_false _ now a tail hA]
          exact hih
        · rw [observe_act_true _ now a tail hP, observe_act_false _ now a tail hA]
          apply Prod.ext
          · dsimp only [projectObservation] at hfst ⊢
            rw [projectTimedTrace_cons_false A.role (a, now) _ hA, hfst]
          · exact hsnd
      · rw [observe_act_true _ now a tail (included a hA), observe_act_true _ now a tail hA]
        apply Prod.ext
        · dsimp only [projectObservation] at hfst ⊢
          rw [projectTimedTrace_cons_true A.role (a, now) _ hA, hfst]
        · exact hsnd

/-- The visible projections of a product observation agree with the observations
of the projected schedules. This holds before requiring the schedule to be runnable. -/
theorem project_product_observation {S T Act : Type}
    {A : GeneralTimed.Automaton S Act} {B : GeneralTimed.Automaton T Act}
    (compat : GeneralTimed.Compatible A B) (now : Real)
    (events : List (GeneralTimed.Event Act)) :
    projectObservation A
        (GeneralTimed.observe (GeneralTimed.product A B compat).role now events) =
      GeneralTimed.observe A.role now (GeneralTimed.project A events) ∧
    projectObservation B
        (GeneralTimed.observe (GeneralTimed.product A B compat).role now events) =
      GeneralTimed.observe B.role now (GeneralTimed.project B events) := by
  rw [GeneralTimed.observe_project A now events, GeneralTimed.observe_project B now events]
  constructor <;> apply projectObservation_observe <;>
    intro a visible <;> simp [visible_product compat a, visible]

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
      cases hv : GeneralTimed.visible A.role a
      · rw [observe_act_false A.role now a tail hv]
        exact hle
      · rw [observe_act_true A.role now a tail hv]
        exact hle

private theorem observe_mem_bounds {S Act : Type} {A : GeneralTimed.Automaton S Act}
    {s t : S} {events : List (GeneralTimed.Event Act)}
    (run : GeneralTimed.Execution A s events t) (now : Real) {entry : Act × Real}
    (hmem : entry ∈ (GeneralTimed.observe A.role now events).1) :
    now ≤ entry.2 ∧ entry.2 ≤ (GeneralTimed.observe A.role now events).2 := by
  induction run generalizing now with
  | nil _ => cases hmem
  | @cons s mid t event tail step tailRun ih =>
    cases event with
    | wait d =>
      have hpos : 0 < d := A.delay_pos step
      have hmem' : entry ∈ (GeneralTimed.observe A.role (now + d) tail).1 := hmem
      obtain ⟨hle₁, hle₂⟩ := ih (now + d) hmem'
      exact ⟨by linarith, hle₂⟩
    | act a =>
      cases hv : GeneralTimed.visible A.role a
      · rw [observe_act_false A.role now a tail hv] at hmem ⊢
        exact ih now hmem
      · rw [observe_act_true A.role now a tail hv] at hmem ⊢
        cases hmem with
        | head => exact ⟨le_refl now, observe_final_ge tailRun now⟩
        | tail _ hmem' => exact ih now hmem'

/-- Observed timestamps of an actual finite execution are nondecreasing. -/
theorem observe_timedOrdered {S Act : Type} {A : GeneralTimed.Automaton S Act}
    {s t : S} {events : List (GeneralTimed.Event Act)}
    (run : GeneralTimed.Execution A s events t) (now : Real) :
    TimedOrdered (GeneralTimed.observe A.role now events).1 := by
  induction run generalizing now with
  | nil _ => exact List.Pairwise.nil
  | @cons s mid t event tail step tailRun ih =>
    cases event with
    | wait d => exact ih (now + d)
    | act a =>
      cases hv : GeneralTimed.visible A.role a
      · rw [observe_act_false A.role now a tail hv]
        exact ih now
      · rw [observe_act_true A.role now a tail hv]
        exact List.Pairwise.cons
          (fun entry hmem => (observe_mem_bounds tailRun now hmem).1)
          (ih now)

/-- Every observed action occurrence is visible under `role`. -/
theorem observe_all_visible {Act : Type} (role : Act → Role) (now : Real)
    (events : List (GeneralTimed.Event Act)) :
    ∀ entry ∈ (GeneralTimed.observe role now events).1,
      GeneralTimed.visible role entry.1 = true := by
  induction events generalizing now with
  | nil =>
    intro entry hmem
    cases hmem
  | cons event tail ih =>
    cases event with
    | wait d => exact ih (now + d)
    | act a =>
      cases hv : GeneralTimed.visible role a
      · rw [observe_act_false role now a tail hv]
        exact ih now
      · rw [observe_act_true role now a tail hv]
        intro entry hmem
        cases hmem with
        | head => exact hv
        | tail _ hmem' => exact ih now entry hmem'

private theorem tr_eq_nil_of_both_proj_nil {S T Act : Type}
    {A : GeneralTimed.Automaton S Act} {B : GeneralTimed.Automaton T Act}
    (compat : GeneralTimed.Compatible A B) {tr : List (Act × Real)}
    (hvis : ∀ entry ∈ tr,
      GeneralTimed.visible (GeneralTimed.product A B compat).role entry.1 = true)
    (hproj₁ : projectTimedTrace A.role tr = [])
    (hproj₂ : projectTimedTrace B.role tr = []) :
    tr = [] := by
  cases tr with
  | nil => rfl
  | cons entry tail =>
    have hvP : GeneralTimed.visible (GeneralTimed.product A B compat).role entry.1 = true :=
      hvis entry List.mem_cons_self
    rw [visible_product compat entry.1] at hvP
    cases hvA : GeneralTimed.visible A.role entry.1
    · have hvB : GeneralTimed.visible B.role entry.1 = true := by
        simp [hvA] at hvP
        exact hvP
      rw [projectTimedTrace_cons_true B.role entry tail hvB] at hproj₂
      cases hproj₂
    · rw [projectTimedTrace_cons_true A.role entry tail hvA] at hproj₁
      cases hproj₁

private theorem head_timestamp_eq_now {S T Act : Type}
    {A : GeneralTimed.Automaton S Act} {B : GeneralTimed.Automaton T Act}
    (compat : GeneralTimed.Compatible A B)
    {s₁ t₁ : S} {events₁ : List (GeneralTimed.Event Act)}
    {s₂ t₂ : T} {events₂ : List (GeneralTimed.Event Act)}
    (run₁ : GeneralTimed.Execution A s₁ events₁ t₁)
    (run₂ : GeneralTimed.Execution B s₂ events₂ t₂)
    {now : Real} {tr : List (Act × Real)}
    (hord : TimedOrdered tr)
    (hvis : ∀ entry ∈ tr,
      GeneralTimed.visible (GeneralTimed.product A B compat).role entry.1 = true)
    (hproj₁ : projectTimedTrace A.role tr = (GeneralTimed.observe A.role now events₁).1)
    (hproj₂ : projectTimedTrace B.role tr = (GeneralTimed.observe B.role now events₂).1)
    (hhas : (∃ a, (a, now) ∈ (GeneralTimed.observe A.role now events₁).1) ∨
      (∃ b, (b, now) ∈ (GeneralTimed.observe B.role now events₂).1)) :
    ∃ x trTail, tr = (x, now) :: trTail := by
  cases tr with
  | nil =>
    rcases hhas with ⟨a, hmem⟩ | ⟨b, hmem⟩
    · rw [← hproj₁] at hmem
      cases hmem
    · rw [← hproj₂] at hmem
      cases hmem
  | cons head trTail =>
    rcases head with ⟨x, τ⟩
    have hge : now ≤ τ := by
      have hvP : GeneralTimed.visible (GeneralTimed.product A B compat).role x = true :=
        hvis (x, τ) List.mem_cons_self
      rw [visible_product compat x] at hvP
      cases hvA : GeneralTimed.visible A.role x
      · have hvB : GeneralTimed.visible B.role x = true := by
          simp [hvA] at hvP
          exact hvP
        have hmemB : (x, τ) ∈ (GeneralTimed.observe B.role now events₂).1 := by
          rw [← hproj₂, projectTimedTrace_cons_true B.role (x, τ) trTail hvB]
          exact List.mem_cons_self
        exact (observe_mem_bounds run₂ now hmemB).1
      · have hmemA : (x, τ) ∈ (GeneralTimed.observe A.role now events₁).1 := by
          rw [← hproj₁, projectTimedTrace_cons_true A.role (x, τ) trTail hvA]
          exact List.mem_cons_self
        exact (observe_mem_bounds run₁ now hmemA).1
    have hle : τ ≤ now := by
      have hmemTr : ∃ c, (c, now) ∈ (x, τ) :: trTail := by
        rcases hhas with ⟨a, hmem⟩ | ⟨b, hmem⟩
        · rw [← hproj₁] at hmem
          exact ⟨a, mem_of_mem_projectTimedTrace hmem⟩
        · rw [← hproj₂] at hmem
          exact ⟨b, mem_of_mem_projectTimedTrace hmem⟩
      rcases hmemTr with ⟨c, hmem⟩
      cases hmem with
      | head => exact le_refl _
      | tail _ hmemTail =>
        cases hord with
        | cons hpw _ => exact hpw (c, now) hmemTail
    have hτ : τ = now := le_antisymm hle hge
    subst hτ
    exact ⟨x, trTail, rfl⟩

section

open GeneralTimed

private theorem consume_visible_head_path {S Act : Type} {A : GeneralTimed.Automaton S Act}
    {s t : S} {steps : List (Event Act × S)}
    (path : ExecutionPath A s steps t)
    (hNoHid : ∀ a mid tail, steps = (.act a, mid) :: tail → visible A.role a = true)
    {now : Real} {x : Act} {rest : List (Act × Real)}
    (hhead : (observe A.role now (pathEvents steps)).1 = (x, now) :: rest) :
    ∃ mid tail,
      steps = (.act x, mid) :: tail ∧
      A.discrete s x mid ∧
      ExecutionPath A mid tail t ∧
      (observe A.role now (pathEvents tail)).1 = rest ∧
      (observe A.role now (pathEvents tail)).2 = (observe A.role now (pathEvents steps)).2 := by
  cases steps with
  | nil => cases hhead
  | cons entry tail =>
    rcases entry with ⟨event, mid⟩
    cases event with
    | wait d =>
      obtain ⟨step, tailPath⟩ := path.uncons
      have hpos : 0 < d := A.delay_pos step
      have hmem : (x, now) ∈ (observe A.role (now + d) (pathEvents tail)).1 := by
        have hhead' : (observe A.role (now + d) (pathEvents tail)).1 = (x, now) :: rest := hhead
        rw [hhead']
        exact List.mem_cons_self
      have hle : now + d ≤ now := (observe_mem_bounds tailPath.toExecution (now + d) hmem).1
      linarith
    | act a =>
      have hva : visible A.role a = true := hNoHid a mid tail rfl
      change (observe A.role now (.act a :: pathEvents tail)).1 = (x, now) :: rest at hhead
      rw [observe_act_true A.role now a (pathEvents tail) hva] at hhead
      dsimp only at hhead
      injection hhead with hpair hrest
      injection hpair with hax _
      subst hax
      obtain ⟨step, tailPath⟩ := path.uncons
      refine ⟨mid, tail, rfl, step, tailPath, hrest, ?_⟩
      change (observe A.role now (pathEvents tail)).2 =
        (observe A.role now (.act _ :: pathEvents tail)).2
      rw [observe_act_true A.role now _ (pathEvents tail) hva]

private theorem paste_timed_execution_path_aux {S T Act : Type}
    {A : GeneralTimed.Automaton S Act} {B : GeneralTimed.Automaton T Act}
    (compat : GeneralTimed.Compatible A B) :
    ∀ (n : Nat) {s₁ t₁ : S} {s₂ t₂ : T}
      (steps₁ : List (Event Act × S))
      (steps₂ : List (Event Act × T)),
      (pathEvents steps₁).length + (pathEvents steps₂).length ≤ n →
      ExecutionPath A s₁ steps₁ t₁ →
      ExecutionPath B s₂ steps₂ t₂ →
      ∀ (now : Real) (tr : List (Act × Real)),
        GeneralTimedTrace.TimedOrdered tr →
        (∀ entry ∈ tr,
          visible (GeneralTimed.product A B compat).role entry.1 = true) →
        GeneralTimedTrace.projectTimedTrace A.role tr =
          (observe A.role now (pathEvents steps₁)).1 →
        GeneralTimedTrace.projectTimedTrace B.role tr =
          (observe B.role now (pathEvents steps₂)).1 →
        (observe A.role now (pathEvents steps₁)).2 =
          (observe B.role now (pathEvents steps₂)).2 →
        ∃ steps : List (Event Act × (S × T)),
          ExecutionPath (GeneralTimed.product A B compat) (s₁, s₂) steps (t₁, t₂) ∧
          observe (GeneralTimed.product A B compat).role now (pathEvents steps) =
            (tr, (observe A.role now (pathEvents steps₁)).2) ∧
          PathRefines A s₁ (projectPathLeft steps) steps₁ ∧
          PathRefines B s₂ (projectPathRight steps) steps₂ := by
  intro n
  induction n with
  | zero =>
    intro s₁ t₁ s₂ t₂ steps₁ steps₂ hlen path₁ path₂ now tr _ hvis hproj₁ hproj₂ _
    cases steps₁ with
    | cons _ _ => simp [pathEvents] at hlen
    | nil =>
      cases steps₂ with
      | cons _ _ => simp [pathEvents] at hlen
      | nil =>
        have ht₁ : t₁ = s₁ := path₁.nil_eq
        have ht₂ : t₂ = s₂ := path₂.nil_eq
        have htr : tr = [] := tr_eq_nil_of_both_proj_nil compat hvis hproj₁ hproj₂
        subst ht₁ ht₂ htr
        exact ⟨[], .nil _, rfl, .nil _, .nil _⟩
  | succ n ih =>
    intro s₁ t₁ s₂ t₂ steps₁ steps₂ hlen path₁ path₂ now tr hord hvis hproj₁ hproj₂ hfin
    by_cases hHid₁ :
        ∃ a mid₁ tail₁, steps₁ = (.act a, mid₁) :: tail₁ ∧ visible A.role a = false
    · rcases hHid₁ with ⟨a, mid₁, tail₁, rfl, hvA⟩
      obtain ⟨step₁, tailPath₁⟩ := path₁.uncons
      have hNeA : A.role a ≠ .absent := A.discrete_labeled step₁
      obtain ⟨hAbsB, hNeP, hvP⟩ := hidden_left_compat compat hNeA hvA
      have hobs₁ : observe A.role now (pathEvents ((.act a, mid₁) :: tail₁)) =
          observe A.role now (pathEvents tail₁) :=
        observe_act_false A.role now a (pathEvents tail₁) hvA
      rw [hobs₁] at hproj₁ hfin ⊢
      have hlen' : (pathEvents tail₁).length + (pathEvents steps₂).length ≤ n := by
        change (.act a :: pathEvents tail₁).length + (pathEvents steps₂).length ≤ n + 1 at hlen
        simp only [List.length_cons] at hlen
        omega
      obtain ⟨tailSteps, tailPath, tailObs, tailRef₁, tailRef₂⟩ :=
        ih tail₁ steps₂ hlen' tailPath₁ path₂ now tr hord hvis hproj₁ hproj₂ hfin
      have prodStep :
          GeneralTimed.Step (GeneralTimed.product A B compat) (s₁, s₂) (.act a) (mid₁, s₂) := by
        rw [product_step_iff compat (.act a)]
        refine ⟨hNeP, ?_, ?_⟩
        · simp [GeneralTimed.AlignedStep, GeneralTimed.Participates, hNeA]
          exact step₁
        · simp [GeneralTimed.AlignedStep, GeneralTimed.Participates, hAbsB]
      refine ⟨(.act a, (mid₁, s₂)) :: tailSteps, .cons prodStep tailPath, ?_,
        .act hNeA tailRef₁, .dropAbsent hAbsB tailRef₂⟩
      change observe (GeneralTimed.product A B compat).role now (.act a :: pathEvents tailSteps) = _
      rw [observe_act_false _ now a (pathEvents tailSteps) hvP]
      exact tailObs
    · by_cases hHid₂ :
          ∃ b mid₂ tail₂, steps₂ = (.act b, mid₂) :: tail₂ ∧ visible B.role b = false
      · rcases hHid₂ with ⟨b, mid₂, tail₂, rfl, hvB⟩
        obtain ⟨step₂, tailPath₂⟩ := path₂.uncons
        have hNeB : B.role b ≠ .absent := B.discrete_labeled step₂
        obtain ⟨hAbsA, hNeP, hvP⟩ := hidden_right_compat compat hNeB hvB
        have hobs₂ : observe B.role now (pathEvents ((.act b, mid₂) :: tail₂)) =
            observe B.role now (pathEvents tail₂) :=
          observe_act_false B.role now b (pathEvents tail₂) hvB
        rw [hobs₂] at hproj₂ hfin
        have hlen' : (pathEvents steps₁).length + (pathEvents tail₂).length ≤ n := by
          change (pathEvents steps₁).length + (.act b :: pathEvents tail₂).length ≤ n + 1 at hlen
          simp only [List.length_cons] at hlen
          omega
        obtain ⟨tailSteps, tailPath, tailObs, tailRef₁, tailRef₂⟩ :=
          ih steps₁ tail₂ hlen' path₁ tailPath₂ now tr hord hvis hproj₁ hproj₂ hfin
        have prodStep :
            GeneralTimed.Step (GeneralTimed.product A B compat) (s₁, s₂) (.act b) (s₁, mid₂) := by
          rw [product_step_iff compat (.act b)]
          refine ⟨hNeP, ?_, ?_⟩
          · simp [GeneralTimed.AlignedStep, GeneralTimed.Participates, hAbsA]
          · simp [GeneralTimed.AlignedStep, GeneralTimed.Participates, hNeB]
            exact step₂
        refine ⟨(.act b, (s₁, mid₂)) :: tailSteps, .cons prodStep tailPath, ?_,
          .dropAbsent hAbsA tailRef₁, .act hNeB tailRef₂⟩
        change observe (GeneralTimed.product A B compat).role now (.act b :: pathEvents tailSteps) = _
        rw [observe_act_false _ now b (pathEvents tailSteps) hvP]
        exact tailObs
      · have hNoHid₁ :
            ∀ a mid tail, steps₁ = (.act a, mid) :: tail → visible A.role a = true := by
          intro a mid tail heq
          cases hv : visible A.role a
          · exact False.elim (hHid₁ ⟨a, mid, tail, heq, hv⟩)
          · rfl
        have hNoHid₂ :
            ∀ b mid tail, steps₂ = (.act b, mid) :: tail → visible B.role b = true := by
          intro b mid tail heq
          cases hv : visible B.role b
          · exact False.elim (hHid₂ ⟨b, mid, tail, heq, hv⟩)
          · rfl
        by_cases hhas :
            (∃ a, (a, now) ∈ (observe A.role now (pathEvents steps₁)).1) ∨
            (∃ b, (b, now) ∈ (observe B.role now (pathEvents steps₂)).1)
        · obtain ⟨x, trTail, rfl⟩ :=
            head_timestamp_eq_now compat path₁.toExecution path₂.toExecution
              hord hvis hproj₁ hproj₂ hhas
          cases hord with
          | cons _ hordTail =>
            have hvisTail : ∀ entry ∈ trTail,
                visible (GeneralTimed.product A B compat).role entry.1 = true :=
              fun entry hmem => hvis entry (List.mem_cons_of_mem _ hmem)
            have hvP : visible (GeneralTimed.product A B compat).role x = true :=
              hvis (x, now) List.mem_cons_self
            have hNeP : (GeneralTimed.product A B compat).role x ≠ .absent :=
              not_absent_of_visible hvP
            cases hvA : visible A.role x <;>
              cases hvB : visible B.role x
            · rw [visible_product compat x, hvA, hvB] at hvP
              cases hvP
            · have hAbsA : A.role x = .absent :=
                absent_left_of_product_visible_not_left compat hvP hvA
              have hNeB : B.role x ≠ .absent := not_absent_of_visible hvB
              rw [projectTimedTrace_cons_false A.role (x, now) trTail hvA] at hproj₁
              rw [projectTimedTrace_cons_true B.role (x, now) trTail hvB] at hproj₂
              obtain ⟨mid₂, tail₂, rfl, step₂, tailPath₂, hproj₂', hfin₂'⟩ :=
                consume_visible_head_path path₂ hNoHid₂ hproj₂.symm
              have hfin' : (observe A.role now (pathEvents steps₁)).2 =
                  (observe B.role now (pathEvents tail₂)).2 :=
                hfin.trans hfin₂'.symm
              have hlen' : (pathEvents steps₁).length + (pathEvents tail₂).length ≤ n := by
                change (pathEvents steps₁).length +
                  (.act x :: pathEvents tail₂).length ≤ n + 1 at hlen
                simp only [List.length_cons] at hlen
                omega
              obtain ⟨tailSteps, tailPath, tailObs, tailRef₁, tailRef₂⟩ :=
                ih steps₁ tail₂ hlen' path₁ tailPath₂ now trTail hordTail hvisTail
                  hproj₁ hproj₂'.symm hfin'
              have prodStep : GeneralTimed.Step (GeneralTimed.product A B compat)
                  (s₁, s₂) (.act x) (s₁, mid₂) := by
                rw [product_step_iff compat (.act x)]
                refine ⟨hNeP, ?_, ?_⟩
                · simp [GeneralTimed.AlignedStep, GeneralTimed.Participates, hAbsA]
                · simp [GeneralTimed.AlignedStep, GeneralTimed.Participates, hNeB]
                  exact step₂
              refine ⟨(.act x, (s₁, mid₂)) :: tailSteps, .cons prodStep tailPath, ?_,
                .dropAbsent hAbsA tailRef₁, .act hNeB tailRef₂⟩
              change observe (GeneralTimed.product A B compat).role now (.act x :: pathEvents tailSteps) = _
              rw [observe_act_true _ now x (pathEvents tailSteps) hvP, tailObs]
            · have hAbsB : B.role x = .absent :=
                absent_right_of_product_visible_not_right compat hvP hvB
              have hNeA : A.role x ≠ .absent := not_absent_of_visible hvA
              rw [projectTimedTrace_cons_true A.role (x, now) trTail hvA] at hproj₁
              rw [projectTimedTrace_cons_false B.role (x, now) trTail hvB] at hproj₂
              obtain ⟨mid₁, tail₁, rfl, step₁, tailPath₁, hproj₁', hfin₁'⟩ :=
                consume_visible_head_path path₁ hNoHid₁ hproj₁.symm
              have hfin' : (observe A.role now (pathEvents tail₁)).2 =
                  (observe B.role now (pathEvents steps₂)).2 :=
                hfin₁'.trans hfin
              have hlen' : (pathEvents tail₁).length + (pathEvents steps₂).length ≤ n := by
                change (.act x :: pathEvents tail₁).length +
                  (pathEvents steps₂).length ≤ n + 1 at hlen
                simp only [List.length_cons] at hlen
                omega
              obtain ⟨tailSteps, tailPath, tailObs, tailRef₁, tailRef₂⟩ :=
                ih tail₁ steps₂ hlen' tailPath₁ path₂ now trTail hordTail hvisTail
                  hproj₁'.symm hproj₂ hfin'
              have prodStep : GeneralTimed.Step (GeneralTimed.product A B compat)
                  (s₁, s₂) (.act x) (mid₁, s₂) := by
                rw [product_step_iff compat (.act x)]
                refine ⟨hNeP, ?_, ?_⟩
                · simp [GeneralTimed.AlignedStep, GeneralTimed.Participates, hNeA]
                  exact step₁
                · simp [GeneralTimed.AlignedStep, GeneralTimed.Participates, hAbsB]
              refine ⟨(.act x, (mid₁, s₂)) :: tailSteps, .cons prodStep tailPath, ?_,
                .act hNeA tailRef₁, .dropAbsent hAbsB tailRef₂⟩
              change observe (GeneralTimed.product A B compat).role now (.act x :: pathEvents tailSteps) = _
              rw [observe_act_true _ now x (pathEvents tailSteps) hvP, tailObs]
              dsimp only
              rw [hfin₁']
            · have hNeA : A.role x ≠ .absent := not_absent_of_visible hvA
              have hNeB : B.role x ≠ .absent := not_absent_of_visible hvB
              rw [projectTimedTrace_cons_true A.role (x, now) trTail hvA] at hproj₁
              rw [projectTimedTrace_cons_true B.role (x, now) trTail hvB] at hproj₂
              obtain ⟨mid₁, tail₁, rfl, step₁, tailPath₁, hproj₁', hfin₁'⟩ :=
                consume_visible_head_path path₁ hNoHid₁ hproj₁.symm
              obtain ⟨mid₂, tail₂, rfl, step₂, tailPath₂, hproj₂', hfin₂'⟩ :=
                consume_visible_head_path path₂ hNoHid₂ hproj₂.symm
              have hfin' : (observe A.role now (pathEvents tail₁)).2 =
                  (observe B.role now (pathEvents tail₂)).2 :=
                (hfin₁'.trans hfin).trans hfin₂'.symm
              have hlen' : (pathEvents tail₁).length + (pathEvents tail₂).length ≤ n := by
                change (.act x :: pathEvents tail₁).length +
                  (.act x :: pathEvents tail₂).length ≤ n + 1 at hlen
                simp only [List.length_cons] at hlen
                omega
              obtain ⟨tailSteps, tailPath, tailObs, tailRef₁, tailRef₂⟩ :=
                ih tail₁ tail₂ hlen' tailPath₁ tailPath₂ now trTail hordTail hvisTail
                  hproj₁'.symm hproj₂'.symm hfin'
              have prodStep : GeneralTimed.Step (GeneralTimed.product A B compat)
                  (s₁, s₂) (.act x) (mid₁, mid₂) := by
                rw [product_step_iff compat (.act x)]
                refine ⟨hNeP, ?_, ?_⟩
                · simp [GeneralTimed.AlignedStep, GeneralTimed.Participates, hNeA]
                  exact step₁
                · simp [GeneralTimed.AlignedStep, GeneralTimed.Participates, hNeB]
                  exact step₂
              refine ⟨(.act x, (mid₁, mid₂)) :: tailSteps, .cons prodStep tailPath, ?_,
                .act hNeA tailRef₁, .act hNeB tailRef₂⟩
              change observe (GeneralTimed.product A B compat).role now (.act x :: pathEvents tailSteps) = _
              rw [observe_act_true _ now x (pathEvents tailSteps) hvP, tailObs]
              dsimp only
              rw [hfin₁']
        · cases steps₁ with
          | nil =>
            cases steps₂ with
            | nil =>
              have ht₁ : t₁ = s₁ := path₁.nil_eq
              have ht₂ : t₂ = s₂ := path₂.nil_eq
              have htr : tr = [] := tr_eq_nil_of_both_proj_nil compat hvis hproj₁ hproj₂
              subst ht₁ ht₂ htr
              exact ⟨[], .nil _, rfl, .nil _, .nil _⟩
            | cons entry₂ tail₂ =>
              rcases entry₂ with ⟨event₂, mid₂⟩
              cases event₂ with
              | act b =>
                have hvb : visible B.role b = true := hNoHid₂ b mid₂ tail₂ rfl
                refine False.elim (hhas (Or.inr ⟨b, ?_⟩))
                change (b, now) ∈ (observe B.role now (.act b :: pathEvents tail₂)).1
                rw [observe_act_true B.role now b (pathEvents tail₂) hvb]
                exact List.mem_cons_self
              | wait d₂ =>
                obtain ⟨step₂, tailPath₂⟩ := path₂.uncons
                have hpos₂ : 0 < d₂ := B.delay_pos step₂
                have hle₂ : now + d₂ ≤
                    (observe B.role (now + d₂) (pathEvents tail₂)).2 :=
                  observe_final_ge tailPath₂.toExecution (now + d₂)
                have hfin' : now =
                    (observe B.role (now + d₂) (pathEvents tail₂)).2 := hfin
                linarith
          | cons entry₁ tail₁ =>
            rcases entry₁ with ⟨event₁, mid₁⟩
            cases event₁ with
            | act a =>
              have hva : visible A.role a = true := hNoHid₁ a mid₁ tail₁ rfl
              refine False.elim (hhas (Or.inl ⟨a, ?_⟩))
              change (a, now) ∈ (observe A.role now (.act a :: pathEvents tail₁)).1
              rw [observe_act_true A.role now a (pathEvents tail₁) hva]
              exact List.mem_cons_self
            | wait d₁ =>
              cases steps₂ with
              | nil =>
                obtain ⟨step₁, tailPath₁⟩ := path₁.uncons
                have hpos₁ : 0 < d₁ := A.delay_pos step₁
                have hle₁ : now + d₁ ≤
                    (observe A.role (now + d₁) (pathEvents tail₁)).2 :=
                  observe_final_ge tailPath₁.toExecution (now + d₁)
                have hfin' :
                    (observe A.role (now + d₁) (pathEvents tail₁)).2 = now := hfin
                linarith
              | cons entry₂ tail₂ =>
                rcases entry₂ with ⟨event₂, mid₂⟩
                cases event₂ with
                | act b =>
                  have hvb : visible B.role b = true := hNoHid₂ b mid₂ tail₂ rfl
                  refine False.elim (hhas (Or.inr ⟨b, ?_⟩))
                  change (b, now) ∈ (observe B.role now (.act b :: pathEvents tail₂)).1
                  rw [observe_act_true B.role now b (pathEvents tail₂) hvb]
                  exact List.mem_cons_self
                | wait d₂ =>
                  obtain ⟨step₁, tailPath₁⟩ := path₁.uncons
                  obtain ⟨step₂, tailPath₂⟩ := path₂.uncons
                  have hpos₁ : 0 < d₁ := A.delay_pos step₁
                  have hpos₂ : 0 < d₂ := B.delay_pos step₂
                  rcases lt_trichotomy d₁ d₂ with hlt | rfl | hgt
                  · obtain ⟨u₂, step₂a, step₂b⟩ := B.delay_split step₂ hpos₁ hlt
                    have remPath₂ :
                        ExecutionPath B u₂ ((.wait (d₂ - d₁), mid₂) :: tail₂) t₂ :=
                      .cons step₂b tailPath₂
                    have hobs₂ :
                        observe B.role (now + d₁)
                            (pathEvents ((.wait (d₂ - d₁), mid₂) :: tail₂)) =
                          observe B.role now (pathEvents ((.wait d₂, mid₂) :: tail₂)) := by
                      change observe B.role (now + d₁) (.wait (d₂ - d₁) :: pathEvents tail₂) =
                        observe B.role now (.wait d₂ :: pathEvents tail₂)
                      simp only [observe]
                      rw [show (now + d₁) + (d₂ - d₁) = now + d₂ by linarith]
                    have hproj₁' : GeneralTimedTrace.projectTimedTrace A.role tr =
                        (observe A.role (now + d₁) (pathEvents tail₁)).1 := hproj₁
                    have hproj₂' : GeneralTimedTrace.projectTimedTrace B.role tr =
                        (observe B.role (now + d₁)
                          (pathEvents ((.wait (d₂ - d₁), mid₂) :: tail₂))).1 := by
                      rw [hobs₂]
                      exact hproj₂
                    have hfin' : (observe A.role (now + d₁) (pathEvents tail₁)).2 =
                        (observe B.role (now + d₁)
                          (pathEvents ((.wait (d₂ - d₁), mid₂) :: tail₂))).2 := by
                      rw [hobs₂]
                      exact hfin
                    have hlen' :
                        (pathEvents tail₁).length +
                          (pathEvents ((.wait (d₂ - d₁), mid₂) :: tail₂)).length ≤ n := by
                      change (.wait d₁ :: pathEvents tail₁).length +
                        (.wait d₂ :: pathEvents tail₂).length ≤ n + 1 at hlen
                      change (pathEvents tail₁).length +
                        (.wait (d₂ - d₁) :: pathEvents tail₂).length ≤ n
                      simp only [List.length_cons] at hlen ⊢
                      omega
                    obtain ⟨tailSteps, tailPath, tailObs, tailRef₁, tailRef₂⟩ :=
                      ih tail₁ ((.wait (d₂ - d₁), mid₂) :: tail₂) hlen' tailPath₁ remPath₂
                        (now + d₁) tr hord hvis hproj₁' hproj₂' hfin'
                    have prodStep : GeneralTimed.Step (GeneralTimed.product A B compat)
                        (s₁, s₂) (.wait d₁) (mid₁, u₂) := ⟨step₁, step₂a⟩
                    exact ⟨(.wait d₁, (mid₁, u₂)) :: tailSteps, .cons prodStep tailPath,
                      tailObs, .waitExact hpos₁ tailRef₁, .waitSplit hpos₁ hlt tailRef₂⟩
                  · have hlen' :
                        (pathEvents tail₁).length + (pathEvents tail₂).length ≤ n := by
                      change (.wait d₁ :: pathEvents tail₁).length +
                        (.wait d₁ :: pathEvents tail₂).length ≤ n + 1 at hlen
                      simp only [List.length_cons] at hlen
                      omega
                    obtain ⟨tailSteps, tailPath, tailObs, tailRef₁, tailRef₂⟩ :=
                      ih tail₁ tail₂ hlen' tailPath₁ tailPath₂
                        (now + d₁) tr hord hvis hproj₁ hproj₂ hfin
                    have prodStep : GeneralTimed.Step (GeneralTimed.product A B compat)
                        (s₁, s₂) (.wait d₁) (mid₁, mid₂) := ⟨step₁, step₂⟩
                    exact ⟨(.wait d₁, (mid₁, mid₂)) :: tailSteps, .cons prodStep tailPath,
                      tailObs, .waitExact hpos₁ tailRef₁, .waitExact hpos₂ tailRef₂⟩
                  · obtain ⟨u₁, step₁a, step₁b⟩ := A.delay_split step₁ hpos₂ hgt
                    have remPath₁ :
                        ExecutionPath A u₁ ((.wait (d₁ - d₂), mid₁) :: tail₁) t₁ :=
                      .cons step₁b tailPath₁
                    have hobs₁ :
                        observe A.role (now + d₂)
                            (pathEvents ((.wait (d₁ - d₂), mid₁) :: tail₁)) =
                          observe A.role now (pathEvents ((.wait d₁, mid₁) :: tail₁)) := by
                      change observe A.role (now + d₂) (.wait (d₁ - d₂) :: pathEvents tail₁) =
                        observe A.role now (.wait d₁ :: pathEvents tail₁)
                      simp only [observe]
                      rw [show (now + d₂) + (d₁ - d₂) = now + d₁ by linarith]
                    have hproj₁' : GeneralTimedTrace.projectTimedTrace A.role tr =
                        (observe A.role (now + d₂)
                          (pathEvents ((.wait (d₁ - d₂), mid₁) :: tail₁))).1 := by
                      rw [hobs₁]
                      exact hproj₁
                    have hproj₂' : GeneralTimedTrace.projectTimedTrace B.role tr =
                        (observe B.role (now + d₂) (pathEvents tail₂)).1 := hproj₂
                    have hfin' :
                        (observe A.role (now + d₂)
                          (pathEvents ((.wait (d₁ - d₂), mid₁) :: tail₁))).2 =
                          (observe B.role (now + d₂) (pathEvents tail₂)).2 := by
                      rw [hobs₁]
                      exact hfin
                    have hlen' :
                        (pathEvents ((.wait (d₁ - d₂), mid₁) :: tail₁)).length +
                          (pathEvents tail₂).length ≤ n := by
                      change (.wait d₁ :: pathEvents tail₁).length +
                        (.wait d₂ :: pathEvents tail₂).length ≤ n + 1 at hlen
                      change (.wait (d₁ - d₂) :: pathEvents tail₁).length +
                        (pathEvents tail₂).length ≤ n
                      simp only [List.length_cons] at hlen ⊢
                      omega
                    obtain ⟨tailSteps, tailPath, tailObs, tailRef₁, tailRef₂⟩ :=
                      ih ((.wait (d₁ - d₂), mid₁) :: tail₁) tail₂ hlen' remPath₁ tailPath₂
                        (now + d₂) tr hord hvis hproj₁' hproj₂' hfin'
                    have prodStep : GeneralTimed.Step (GeneralTimed.product A B compat)
                        (s₁, s₂) (.wait d₂) (u₁, mid₂) := ⟨step₁a, step₂⟩
                    refine ⟨(.wait d₂, (u₁, mid₂)) :: tailSteps, .cons prodStep tailPath, ?_,
                      .waitSplit hpos₂ hgt tailRef₁, .waitExact hpos₂ tailRef₂⟩
                    change observe (GeneralTimed.product A B compat).role (now + d₂) (pathEvents tailSteps) =
                      (tr, (observe A.role now (pathEvents ((.wait d₁, mid₁) :: tail₁))).2)
                    rw [tailObs, hobs₁]

/-- Finite execution-level pasting theorem for compatible general timed automata:
given explicit component execution paths between arbitrary endpoints whose visible
occurrences at common start time `now` match the projections of a timestamp-ordered
product-visible trace `tr` and whose final times agree, there exists an explicit
product execution path between the paired endpoints with exact observation
`(tr, (observe A.role now (pathEvents steps₁)).2)` whose pointwise left and right
projections refine the exact two supplied local paths. -/
theorem paste_timed_execution_path {S T Act : Type}
    {A : GeneralTimed.Automaton S Act} {B : GeneralTimed.Automaton T Act}
    (compat : GeneralTimed.Compatible A B)
    {s₁ t₁ : S} {steps₁ : List (Event Act × S)}
    {s₂ t₂ : T} {steps₂ : List (Event Act × T)}
    (path₁ : ExecutionPath A s₁ steps₁ t₁)
    (path₂ : ExecutionPath B s₂ steps₂ t₂)
    (now : Real) (tr : List (Act × Real))
    (hord : GeneralTimedTrace.TimedOrdered tr)
    (hvis : ∀ entry ∈ tr,
      visible (GeneralTimed.product A B compat).role entry.1 = true)
    (hproj₁ : GeneralTimedTrace.projectTimedTrace A.role tr =
      (observe A.role now (pathEvents steps₁)).1)
    (hproj₂ : GeneralTimedTrace.projectTimedTrace B.role tr =
      (observe B.role now (pathEvents steps₂)).1)
    (hfin : (observe A.role now (pathEvents steps₁)).2 =
      (observe B.role now (pathEvents steps₂)).2) :
    ∃ steps : List (Event Act × (S × T)),
      ExecutionPath (GeneralTimed.product A B compat) (s₁, s₂) steps (t₁, t₂) ∧
      observe (GeneralTimed.product A B compat).role now (pathEvents steps) =
        (tr, (observe A.role now (pathEvents steps₁)).2) ∧
      PathRefines A s₁ (projectPathLeft steps) steps₁ ∧
      PathRefines B s₂ (projectPathRight steps) steps₂ :=
  paste_timed_execution_path_aux compat
    ((pathEvents steps₁).length + (pathEvents steps₂).length)
    steps₁ steps₂ (le_refl _) path₁ path₂ now tr hord hvis hproj₁ hproj₂ hfin

/-- Corollary of `paste_timed_execution_path` for initial finite execution paths. -/
theorem paste_finite_run_path {S T Act : Type}
    {A : GeneralTimed.Automaton S Act} {B : GeneralTimed.Automaton T Act}
    (compat : GeneralTimed.Compatible A B)
    {s₁ t₁ : S} {steps₁ : List (Event Act × S)}
    {s₂ t₂ : T} {steps₂ : List (Event Act × T)}
    (run₁ : FiniteRunPath A s₁ steps₁ t₁)
    (run₂ : FiniteRunPath B s₂ steps₂ t₂)
    (now : Real) (tr : List (Act × Real))
    (hord : GeneralTimedTrace.TimedOrdered tr)
    (hvis : ∀ entry ∈ tr,
      visible (GeneralTimed.product A B compat).role entry.1 = true)
    (hproj₁ : GeneralTimedTrace.projectTimedTrace A.role tr =
      (observe A.role now (pathEvents steps₁)).1)
    (hproj₂ : GeneralTimedTrace.projectTimedTrace B.role tr =
      (observe B.role now (pathEvents steps₂)).1)
    (hfin : (observe A.role now (pathEvents steps₁)).2 =
      (observe B.role now (pathEvents steps₂)).2) :
    ∃ steps : List (Event Act × (S × T)),
      FiniteRunPath (GeneralTimed.product A B compat) (s₁, s₂) steps (t₁, t₂) ∧
      observe (GeneralTimed.product A B compat).role now (pathEvents steps) =
        (tr, (observe A.role now (pathEvents steps₁)).2) ∧
      PathRefines A s₁ (projectPathLeft steps) steps₁ ∧
      PathRefines B s₂ (projectPathRight steps) steps₂ := by
  obtain ⟨steps, path, hobs, href₁, href₂⟩ :=
    paste_timed_execution_path compat run₁.2 run₂.2 now tr hord hvis hproj₁ hproj₂ hfin
  exact ⟨steps, ⟨⟨run₁.1, run₂.1⟩, path⟩, hobs, href₁, href₂⟩

end

/-- Finite timed-trace pasting for compatible general timed automata: given actual
component executions between arbitrary endpoints whose visible occurrences at common
start time `now` match the projections of a timestamp-ordered product-visible trace `tr`
and whose final times agree, there exists an actual product execution between the paired
endpoints with exact observation `(tr, (observe A.role now events₁).2)`. -/
theorem paste_timed_observation {S T Act : Type}
    {A : GeneralTimed.Automaton S Act} {B : GeneralTimed.Automaton T Act}
    (compat : GeneralTimed.Compatible A B)
    {s₁ t₁ : S} {events₁ : List (GeneralTimed.Event Act)}
    {s₂ t₂ : T} {events₂ : List (GeneralTimed.Event Act)}
    (run₁ : GeneralTimed.Execution A s₁ events₁ t₁)
    (run₂ : GeneralTimed.Execution B s₂ events₂ t₂)
    (now : Real) (tr : List (Act × Real))
    (hord : TimedOrdered tr)
    (hvis : ∀ entry ∈ tr,
      GeneralTimed.visible (GeneralTimed.product A B compat).role entry.1 = true)
    (hproj₁ : projectTimedTrace A.role tr = (GeneralTimed.observe A.role now events₁).1)
    (hproj₂ : projectTimedTrace B.role tr = (GeneralTimed.observe B.role now events₂).1)
    (hfin : (GeneralTimed.observe A.role now events₁).2 =
      (GeneralTimed.observe B.role now events₂).2) :
    ∃ events,
      GeneralTimed.Execution (GeneralTimed.product A B compat) (s₁, s₂) events (t₁, t₂) ∧
      GeneralTimed.observe (GeneralTimed.product A B compat).role now events =
        (tr, (GeneralTimed.observe A.role now events₁).2) := by
  obtain ⟨steps₁, rfl, path₁⟩ := GeneralTimed.ExecutionPath.ofExecution run₁
  obtain ⟨steps₂, rfl, path₂⟩ := GeneralTimed.ExecutionPath.ofExecution run₂
  obtain ⟨steps, path, obs, _, _⟩ :=
    paste_timed_execution_path compat path₁ path₂ now tr hord hvis hproj₁ hproj₂ hfin
  exact ⟨GeneralTimed.pathEvents steps, path.toExecution, obs⟩

/-- Corollary of `paste_timed_observation` for initial finite runs. -/
theorem paste_finite_run {S T Act : Type}
    {A : GeneralTimed.Automaton S Act} {B : GeneralTimed.Automaton T Act}
    (compat : GeneralTimed.Compatible A B)
    {s₁ t₁ : S} {events₁ : List (GeneralTimed.Event Act)}
    {s₂ t₂ : T} {events₂ : List (GeneralTimed.Event Act)}
    (run₁ : GeneralTimed.FiniteRun A s₁ events₁ t₁)
    (run₂ : GeneralTimed.FiniteRun B s₂ events₂ t₂)
    (now : Real) (tr : List (Act × Real))
    (hord : TimedOrdered tr)
    (hvis : ∀ entry ∈ tr,
      GeneralTimed.visible (GeneralTimed.product A B compat).role entry.1 = true)
    (hproj₁ : projectTimedTrace A.role tr = (GeneralTimed.observe A.role now events₁).1)
    (hproj₂ : projectTimedTrace B.role tr = (GeneralTimed.observe B.role now events₂).1)
    (hfin : (GeneralTimed.observe A.role now events₁).2 =
      (GeneralTimed.observe B.role now events₂).2) :
    ∃ events,
      GeneralTimed.FiniteRun (GeneralTimed.product A B compat) (s₁, s₂) events (t₁, t₂) ∧
      GeneralTimed.observe (GeneralTimed.product A B compat).role now events =
        (tr, (GeneralTimed.observe A.role now events₁).2) := by
  obtain ⟨events, exec, hobs⟩ :=
    paste_timed_observation compat run₁.2 run₂.2 now tr hord hvis hproj₁ hproj₂ hfin
  exact ⟨events, ⟨⟨run₁.1, run₂.1⟩, exec⟩, hobs⟩

/-- Finite timed-trace composition theorem: an observation is a finite trace of the
compatible product iff its timestamps are nondecreasing, all labels are visible in the
product, and its projections are finite traces of the two components. -/
theorem hasFiniteTrace_product_iff {S T Act : Type}
    {A : GeneralTimed.Automaton S Act} {B : GeneralTimed.Automaton T Act}
    (compat : GeneralTimed.Compatible A B) (obs : List (Act × Real) × Real) :
    HasFiniteTrace (GeneralTimed.product A B compat) obs ↔
      TimedOrdered obs.1 ∧
      (∀ entry ∈ obs.1,
        GeneralTimed.visible (GeneralTimed.product A B compat).role entry.1 = true) ∧
      HasFiniteTrace A (projectObservation A obs) ∧
      HasFiniteTrace B (projectObservation B obs) := by
  constructor
  · rintro ⟨s, events, t, ⟨hinit, run⟩, hobs⟩
    have hproj := project_product_observation compat 0 events
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← hobs]
      exact observe_timedOrdered run 0
    · rw [← hobs]
      exact observe_all_visible (GeneralTimed.product A B compat).role 0 events
    · refine ⟨s.1, GeneralTimed.project A events, t.1,
        ⟨hinit.1, GeneralTimed.project_left compat run⟩, ?_⟩
      rw [← hobs]
      exact hproj.1.symm
    · refine ⟨s.2, GeneralTimed.project B events, t.2,
        ⟨hinit.2, GeneralTimed.project_right compat run⟩, ?_⟩
      rw [← hobs]
      exact hproj.2.symm
  · rintro ⟨hord, hvis, ⟨s₁, events₁, t₁, run₁, hobs₁⟩, ⟨s₂, events₂, t₂, run₂, hobs₂⟩⟩
    have hproj₁ : projectTimedTrace A.role obs.1 = (GeneralTimed.observe A.role 0 events₁).1 :=
      (congrArg Prod.fst hobs₁).symm
    have hproj₂ : projectTimedTrace B.role obs.1 = (GeneralTimed.observe B.role 0 events₂).1 :=
      (congrArg Prod.fst hobs₂).symm
    have hfin₁ : (GeneralTimed.observe A.role 0 events₁).2 = obs.2 :=
      by simpa only [projectObservation] using (congrArg Prod.snd hobs₁)
    have hfin₂ : (GeneralTimed.observe B.role 0 events₂).2 = obs.2 :=
      by simpa only [projectObservation] using (congrArg Prod.snd hobs₂)
    have hfin : (GeneralTimed.observe A.role 0 events₁).2 =
        (GeneralTimed.observe B.role 0 events₂).2 :=
      hfin₁.trans hfin₂.symm
    obtain ⟨events, run, hobs⟩ :=
      paste_finite_run compat run₁ run₂ 0 obs.1 hord hvis hproj₁ hproj₂ hfin
    exact ⟨(s₁, s₂), events, (t₁, t₂), run, hobs.trans (Prod.ext rfl hfin₁)⟩

end DistributedAlgorithms.IOA.GeneralTimedTrace
