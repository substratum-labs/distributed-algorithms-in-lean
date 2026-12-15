import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
import DistributedAlgorithms.IOA.TimedConsensusLowerBound

namespace DistributedAlgorithms.IOA.TimedConsensusUncertainty

open DistributedAlgorithms.IOA.TimedConsensusLowerBound
  (OutMsg DecisionRecord LocalState StepOutput LocalProgram)

universe u v

/-! ## Section 1: Timing Uncertainty Parameters and Elementary Helpers -/

/-- Timing parameters `(a, b, d)` satisfying `0 < a ≤ min(b, d)`. -/
structure UncertaintyParams where
  a : ℝ
  b : ℝ
  d : ℝ
  ha : 0 < a
  hab : a ≤ b
  had : a ≤ d

theorem UncertaintyParams.hb (U : UncertaintyParams) : 0 < U.b :=
  lt_of_lt_of_le U.ha U.hab

theorem UncertaintyParams.hd (U : UncertaintyParams) : 0 < U.d :=
  lt_of_lt_of_le U.ha U.had

/-- The strict real-time consensus lower-bound threshold `(f - 1) * d + (b / a) * d`. -/
noncomputable def strictDeadline (U : UncertaintyParams) (f : ℕ) : ℝ :=
  ((f - 1 : ℕ) : ℝ) * U.d + (U.b / U.a) * U.d

theorem strictDeadline_eq_sub (U : UncertaintyParams) {f : ℕ} (hf1 : 1 ≤ f) :
    strictDeadline U f = ((f : ℝ) - 1) * U.d + (U.b / U.a) * U.d := by
  unfold strictDeadline
  rw [Nat.cast_sub hf1, Nat.cast_one]

theorem exists_nat_mul_ge {step : ℝ} (hstep : 0 < step) (base T : ℝ) :
    ∃ N : ℕ, T ≤ base + (N : ℝ) * step := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((T - base) / step)
  refine ⟨N, ?_⟩
  have h1 : (T - base) / step * step < (N : ℝ) * step :=
    mul_lt_mul_of_pos_right hN hstep
  have h2 : (T - base) / step * step = T - base := by
    have hne : step ≠ 0 := ne_of_gt hstep
    field_simp
  linarith

/-- There exists a minimal positive fast-tick count `m` spanning at least one message delay `d`. -/
theorem exists_block_ticks (U : UncertaintyParams) :
    ∃ m : ℕ, 1 ≤ m ∧ ((m - 1 : ℕ) : ℝ) * U.a < U.d ∧ U.d ≤ (m : ℝ) * U.a := by
  classical
  have hex : ∃ k : ℕ, U.d ≤ (k : ℝ) * U.a := by
    obtain ⟨k, hk⟩ := exists_nat_mul_ge U.ha 0 U.d
    exact ⟨k, by linarith⟩
  let m := Nat.find hex
  have hm_ge : U.d ≤ (m : ℝ) * U.a := Nat.find_spec hex
  have hm1 : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0] at hm_ge
    simp only [Nat.cast_zero, zero_mul] at hm_ge
    linarith [U.hd]
  have hm_lt : ((m - 1 : ℕ) : ℝ) * U.a < U.d := by
    have hnot : ¬ (U.d ≤ ((m - 1 : ℕ) : ℝ) * U.a) :=
      Nat.find_min hex (by omega : m - 1 < m)
    exact lt_of_not_ge hnot
  exact ⟨m, hm1, hm_lt, hm_ge⟩

theorem exists_outsider {n : ℕ} {F : Finset (Fin n)} (hF : F.card < n) :
    ∃ w : Fin n, w ∉ F := by
  by_contra h
  push Not at h
  have hsub : (Finset.univ : Finset (Fin n)) ⊆ F := fun i _ => h i
  have hle := Finset.card_le_card hsub
  rw [Finset.card_univ, Fintype.card_fin] at hle
  omega

/-- Local `concatMap` to avoid cross-version `List.bind`/`List.flatMap` naming drift. -/
def concatMap {α β : Type*} (f : α → List β) : List α → List β
  | [] => []
  | x :: xs => f x ++ concatMap f xs

theorem concatMap_congr {α β : Type*} {f g : α → List β} {l : List α}
    (h : ∀ x ∈ l, f x = g x) : concatMap f l = concatMap g l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [concatMap]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem concatMap_nil_fn {α β : Type*} (l : List α) :
    concatMap (fun _ => ([] : List β)) l = [] := by
  induction l with
  | nil => rfl
  | cons _ xs ih => simp [concatMap, ih]

theorem take_self_length {α : Type*} (l : List α) : l.take l.length = l := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [ih]

theorem drop_self_length {α : Type*} (l : List α) : l.drop l.length = [] := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [ih]

theorem take_append_le {α : Type*} (l₁ l₂ : List α) {k : ℕ} (hk : k ≤ l₁.length) :
    (l₁ ++ l₂).take k = l₁.take k := List.take_append_of_le_length hk

theorem drop_append_le {α : Type*} (l₁ l₂ : List α) {k : ℕ} (hk : k ≤ l₁.length) :
    (l₁ ++ l₂).drop k = l₁.drop k ++ l₂ := List.drop_append_of_le_length hk

theorem mem_of_mem_take {α : Type*} {l : List α} {k : ℕ} {x : α} (hx : x ∈ l.take k) :
    x ∈ l := by
  induction l generalizing k with
  | nil => simp at hx
  | cons a as ih =>
    cases k with
    | zero => simp [List.take] at hx
    | succ k =>
      simp only [List.take, List.mem_cons] at hx ⊢
      rcases hx with rfl | htail
      · exact Or.inl rfl
      · exact Or.inr (ih htail)

theorem mem_of_mem_drop {α : Type*} {l : List α} {k : ℕ} {x : α} (hx : x ∈ l.drop k) :
    x ∈ l := by
  induction l generalizing k with
  | nil => simp at hx
  | cons a as ih =>
    cases k with
    | zero => exact hx
    | succ k =>
      simp only [List.drop] at hx
      exact List.mem_cons_of_mem a (ih hx)

theorem take_succ_eq_append {α : Type*} (l : List α) (j : ℕ) (hj : j < l.length) :
    ∃ x, l.take (j + 1) = l.take j ++ [x] := by
  induction l generalizing j with
  | nil => simp at hj
  | cons a as ih =>
    cases j with
    | zero => exact ⟨a, rfl⟩
    | succ j =>
      simp only [List.length_cons] at hj
      obtain ⟨x, hx⟩ := ih j (by omega)
      exact ⟨x, by simp [List.take, hx]⟩

theorem filter_append_aux {α : Type*} (p : α → Bool) (l₁ l₂ : List α) :
    (l₁ ++ l₂).filter p = l₁.filter p ++ l₂.filter p := by
  induction l₁ with
  | nil => rfl
  | cons a as ih =>
    simp only [List.cons_append, List.filter]
    cases p a <;> simp [ih]

theorem forall₂_length {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) : l₁.length = l₂.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem forall₂_take {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) (k : ℕ) : List.Forall₂ R (l₁.take k) (l₂.take k) := by
  induction h generalizing k with
  | nil => simp
  | cons hab _ ih =>
    cases k with
    | zero => exact .nil
    | succ k => exact .cons hab (ih k)

theorem forall₂_drop {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) (k : ℕ) : List.Forall₂ R (l₁.drop k) (l₂.drop k) := by
  induction h generalizing k with
  | nil => simp
  | cons hab htail ih =>
    cases k with
    | zero => exact .cons hab htail
    | succ k => exact ih k

theorem forall₂_append {α β : Type*} {R : α → β → Prop} {l₁ r₁ : List α} {l₂ r₂ : List β}
    (hl : List.Forall₂ R l₁ l₂) (hr : List.Forall₂ R r₁ r₂) :
    List.Forall₂ R (l₁ ++ r₁) (l₂ ++ r₂) := by
  induction hl with
  | nil => exact hr
  | cons hab _ ih => exact .cons hab ih

theorem forall₂_map_eq {α β γ : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    {f : α → γ} {g : β → γ} (h : List.Forall₂ R l₁ l₂) (hfg : ∀ x y, R x y → f x = g y) :
    l₁.map f = l₂.map g := by
  induction h with
  | nil => rfl
  | cons hab _ ih =>
    simp only [List.map_cons, hfg _ _ hab, ih]

theorem forall₂_mem_right {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {y : β} (hy : y ∈ l₂) : ∃ x ∈ l₁, R x y := by
  induction h with
  | nil => simp at hy
  | cons hab _ ih =>
    simp only [List.mem_cons] at hy
    rcases hy with rfl | htail
    · exact ⟨_, by simp, hab⟩
    · obtain ⟨x, hx, hxy⟩ := ih htail
      exact ⟨x, List.mem_cons_of_mem _ hx, hxy⟩

theorem forall₂_refl_of_mem {α : Type*} {R : α → α → Prop} {l : List α}
    (h : ∀ x ∈ l, R x x) : List.Forall₂ R l l := by
  induction l with
  | nil => exact .nil
  | cons a as ih =>
    exact .cons (h a (by simp)) (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))

theorem forall₂_map_same_list {α β γ : Type*} {R : β → γ → Prop} {l : List α}
    {f : α → β} {g : α → γ} (h : ∀ x ∈ l, R (f x) (g x)) :
    List.Forall₂ R (l.map f) (l.map g) := by
  induction l with
  | nil => exact .nil
  | cons a as ih =>
    exact .cons (h a (by simp)) (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))

theorem discrete_ivt {N : ℕ} {P : ℕ → Prop} (h0 : P 0) (hN : ¬ P N) :
    ∃ j < N, P j ∧ ¬ P (j + 1) := by
  induction N with
  | zero => exact False.elim (hN h0)
  | succ k ih =>
    by_cases hk : P k
    · exact ⟨k, Nat.lt_succ_self k, hk, hN⟩
    · obtain ⟨j, hj, hPj, hPsucc⟩ := ih hk
      exact ⟨j, Nat.lt_succ_of_lt hj, hPj, hPsucc⟩

/-! ## Section 2: Concrete Synchronized-Tick Execution Model -/

/-- Per-process action at a tick: normal deterministic step or unique crash emitting a prefix
    of nominal sends and making no decision. -/
inductive ProcAction where
  | step : ProcAction
  | crash (prefLen : ℕ) : ProcAction
  deriving DecidableEq

/-- A queued message on a directed channel `(src, dst)` recording send time and payload. -/
structure QueuedMsg (M : Type v) where
  sendTime : ℝ
  payload : M

/-- Global configuration after a finite number of synchronized ticks. -/
structure Config (n : ℕ) (S : Type u) (M : Type v) where
  loc : Fin n → LocalState S
  alive : Fin n → Bool
  queues : Fin n → Fin n → List (QueuedMsg M)

/-- Adversary choices at one synchronized tick: global real time, per-channel prefix counts
    delivered before local steps, and per-process step/crash actions. -/
structure TickSpec (n : ℕ) where
  time : ℝ
  deliv : Fin n → Fin n → ℕ
  act : Fin n → ProcAction

variable {n : ℕ} {S : Type u} {M : Type v}

/-- Initial configuration before tick `0` with simultaneous Boolean input and empty channels. -/
def initConfig (P : LocalProgram n S M) (input : Fin n → Bool) : Config n S M where
  loc i := ⟨P.init i (input i), none⟩
  alive _ := true
  queues _ _ := []

/-- Ordered incoming batch for recipient `q` obtained from chosen directed-channel prefixes,
    stripping timestamps so `LocalProgram` never observes real time. -/
def deliveredInbox (cfg : Config n S M) (deliv : Fin n → Fin n → ℕ) (q : Fin n) :
    List (Fin n × M) :=
  concatMap (fun u => ((cfg.queues u q).take (deliv u q)).map (fun m => (u, m.payload)))
    (List.finRange n)

theorem deliveredInbox_zero (cfg : Config n S M) (q : Fin n) :
    deliveredInbox cfg (fun _ _ => 0) q = [] := by
  unfold deliveredInbox
  have hcongr :
      concatMap (fun u => ((cfg.queues u q).take 0).map (fun m => (u, m.payload)))
        (List.finRange n) =
      concatMap (fun _ => ([] : List (Fin n × M))) (List.finRange n) :=
    concatMap_congr (fun _ _ => rfl)
  rw [hcongr, concatMap_nil_fn]

/-- Preserve the latched first decision, or record a new first decision at tick `(k, t)`. -/
def updateLatched (latched : Option DecisionRecord) (dec : Option Bool) (k : ℕ) (t : ℝ) :
    Option DecisionRecord :=
  match latched, dec with
  | some d, _ => some d
  | none, some b => some ⟨b, k, t⟩
  | none, none => none

theorem updateLatched_some (d : DecisionRecord) (dec : Option Bool) (k : ℕ) (t : ℝ) :
    updateLatched (some d) dec k t = some d := rfl

theorem updateLatched_map_val (latched : Option DecisionRecord) (dec : Option Bool)
    (k₁ k₂ : ℕ) (t₁ t₂ : ℝ) :
    (updateLatched latched dec k₁ t₁).map DecisionRecord.value =
      (updateLatched latched dec k₂ t₂).map DecisionRecord.value := by
  cases latched <;> cases dec <;> rfl

theorem updateLatched_map_val_congr {l₁ l₂ : Option DecisionRecord} {dec : Option Bool}
    {k₁ k₂ : ℕ} {t₁ t₂ : ℝ}
    (h : l₁.map DecisionRecord.value = l₂.map DecisionRecord.value) :
    (updateLatched l₁ dec k₁ t₁).map DecisionRecord.value =
      (updateLatched l₂ dec k₂ t₂).map DecisionRecord.value := by
  cases l₁ <;> cases l₂ <;> cases dec <;> simp [updateLatched] at h ⊢ <;> exact h

/-- Nominal local step output of process `i` after receiving its delivered batch at a tick. -/
def procTickOutput (P : LocalProgram n S M) (cfg : Config n S M) (tk : TickSpec n)
    (i : Fin n) : StepOutput n M S :=
  P.step i (P.deliver i (cfg.loc i).state (deliveredInbox cfg tk.deliv i))

/-- Actual ordered outgoing sends emitted by process `i` at a tick. -/
def procEmitted (P : LocalProgram n S M) (cfg : Config n S M) (tk : TickSpec n)
    (i : Fin n) : List (OutMsg n M) :=
  if cfg.alive i then
    let out := procTickOutput P cfg tk i
    match tk.act i with
    | .step => out.sends
    | .crash prefLen => out.sends.take prefLen
  else
    []

/-- Execute one globally synchronized tick: deliver chosen channel prefixes, then run each
    process's deterministic step or crash transition, appending fresh sends to the queues. -/
def applyTick (P : LocalProgram n S M) (k : ℕ) (cfg : Config n S M) (tk : TickSpec n) :
    Config n S M where
  loc i :=
    if cfg.alive i then
      match tk.act i with
      | .step =>
        let out := procTickOutput P cfg tk i
        ⟨out.state, updateLatched (cfg.loc i).latched out.decision k tk.time⟩
      | .crash _ =>
        cfg.loc i
    else
      cfg.loc i
  alive i :=
    if cfg.alive i then
      match tk.act i with
      | .step => true
      | .crash _ => false
    else
      false
  queues u q :=
    (cfg.queues u q).drop (tk.deliv u q) ++
      ((procEmitted P cfg tk u).filter (fun m => decide (m.dst = q))).map
        (fun m => ⟨tk.time, m.payload⟩)

theorem applyTick_alive_false_of_false (P : LocalProgram n S M) (k : ℕ) (cfg : Config n S M)
    (tk : TickSpec n) {i : Fin n} (h : cfg.alive i = false) :
    (applyTick P k cfg tk).alive i = false := by
  simp [applyTick, h]

theorem applyTick_alive_eq_of_step (P : LocalProgram n S M) (k : ℕ) (cfg : Config n S M)
    (tk : TickSpec n) (hstep : ∀ i, tk.act i = .step) :
    (applyTick P k cfg tk).alive = cfg.alive := by
  funext i
  simp only [applyTick, hstep i]
  cases cfg.alive i <;> rfl

theorem applyTick_latched_some (P : LocalProgram n S M) (k : ℕ) (cfg : Config n S M)
    (tk : TickSpec n) {i : Fin n} {d : DecisionRecord}
    (h : (cfg.loc i).latched = some d) :
    ((applyTick P k cfg tk).loc i).latched = some d := by
  simp only [applyTick]
  cases ha : cfg.alive i
  · simpa using h
  · cases hact : tk.act i
    · simp [updateLatched, h]
    · simpa using h

/-- Legality of channel deliveries and crash prefix lengths at a single tick. -/
structure LegalTickBody (P : LocalProgram n S M) (U : UncertaintyParams)
    (cfg : Config n S M) (tk : TickSpec n) : Prop where
  deliv_le : ∀ u q, tk.deliv u q ≤ (cfg.queues u q).length
  recv_strict : ∀ u q, ∀ m ∈ (cfg.queues u q).take (tk.deliv u q), m.sendTime < tk.time
  delay_bound : ∀ u q, ∀ m ∈ (cfg.queues u q).drop (tk.deliv u q), tk.time < m.sendTime + U.d
  crash_le : ∀ i prefLen, cfg.alive i = true → tk.act i = .crash prefLen →
    prefLen ≤ (procTickOutput P cfg tk i).sends.length

/-- Finite execution prefix as a non-empty snoc-list of synchronized ticks starting at tick `0`. -/
inductive Trace (n : ℕ) where
  | first (input : Fin n → Bool) (tk0 : TickSpec n)
  | snoc (prev : Trace n) (tk : TickSpec n)

def Trace.input : Trace n → (Fin n → Bool)
  | .first input _ => input
  | .snoc prev _ => prev.input

def Trace.lastTickIdx : Trace n → ℕ
  | .first _ _ => 0
  | .snoc prev _ => prev.lastTickIdx + 1

def Trace.lastTime : Trace n → ℝ
  | .first _ tk0 => tk0.time
  | .snoc _ tk => tk.time

def Trace.lastTick : Trace n → TickSpec n
  | .first _ tk0 => tk0
  | .snoc _ tk => tk

def Trace.config (P : LocalProgram n S M) : Trace n → Config n S M
  | .first input tk0 => applyTick P 0 (initConfig P input) tk0
  | .snoc prev tk => applyTick P (prev.lastTickIdx + 1) (prev.config P) tk

def Trace.preConfig (P : LocalProgram n S M) : Trace n → Config n S M
  | .first input _ => initConfig P input
  | .snoc prev _ => prev.config P

@[simp] theorem Trace.lastTick_time (tr : Trace n) :
    tr.lastTick.time = tr.lastTime := by cases tr <;> rfl

theorem Trace.preConfig_snoc (P : LocalProgram n S M) (prev : Trace n) (tk : TickSpec n) :
    (Trace.snoc prev tk).preConfig P = prev.config P := by
  cases prev <;> rfl

theorem Trace.config_eq_applyTick (P : LocalProgram n S M) (tr : Trace n) :
    tr.config P = applyTick P tr.lastTickIdx (tr.preConfig P) tr.lastTick := by
  cases tr with
  | first input tk0 => rfl
  | snoc prev tk =>
    simp only [Trace.config, Trace.lastTickIdx, Trace.lastTick]
    rw [Trace.preConfig_snoc]

/-- Replace the final tick of a trace while keeping its entire earlier prefix unchanged. -/
def Trace.replaceLast : Trace n → TickSpec n → Trace n
  | .first input _, tk' => .first input tk'
  | .snoc prev _, tk' => .snoc prev tk'

@[simp] theorem Trace.input_replaceLast (tr : Trace n) (tk' : TickSpec n) :
    (tr.replaceLast tk').input = tr.input := by
  cases tr <;> rfl

@[simp] theorem Trace.lastTickIdx_replaceLast (tr : Trace n) (tk' : TickSpec n) :
    (tr.replaceLast tk').lastTickIdx = tr.lastTickIdx := by
  cases tr <;> rfl

@[simp] theorem Trace.lastTime_replaceLast (tr : Trace n) (tk' : TickSpec n) :
    (tr.replaceLast tk').lastTime = tk'.time := by
  cases tr <;> rfl

@[simp] theorem Trace.lastTick_replaceLast (tr : Trace n) (tk' : TickSpec n) :
    (tr.replaceLast tk').lastTick = tk' := by
  cases tr <;> rfl

@[simp] theorem Trace.preConfig_replaceLast (P : LocalProgram n S M) (tr : Trace n)
    (tk' : TickSpec n) :
    (tr.replaceLast tk').preConfig P = tr.preConfig P := by
  cases tr <;> rfl

theorem Trace.config_replaceLast (P : LocalProgram n S M) (tr : Trace n) (tk' : TickSpec n) :
    (tr.replaceLast tk').config P = applyTick P tr.lastTickIdx (tr.preConfig P) tk' := by
  rw [Trace.config_eq_applyTick]
  simp

/-- Full legality predicate for a finite synchronized-tick trace under parameters `U`. -/
def LegalTrace (P : LocalProgram n S M) (U : UncertaintyParams) : Trace n → Prop
  | .first input tk0 =>
      tk0.time = 0 ∧ LegalTickBody P U (initConfig P input) tk0
  | .snoc prev tk =>
      LegalTrace P U prev ∧
      prev.lastTime + U.a ≤ tk.time ∧
      tk.time ≤ prev.lastTime + U.b ∧
      LegalTickBody P U (prev.config P) tk

theorem LegalTrace.lastTickBody {P : LocalProgram n S M} {U : UncertaintyParams} {tr : Trace n}
    (h : LegalTrace P U tr) : LegalTickBody P U (tr.preConfig P) tr.lastTick := by
  cases tr with
  | first input tk0 => exact h.2
  | snoc prev tk =>
    rw [Trace.preConfig_snoc]
    exact h.2.2.2

theorem legalTrace_replaceLast {P : LocalProgram n S M} {U : UncertaintyParams}
    {tr : Trace n} {tk' : TickSpec n}
    (h : LegalTrace P U tr) (htime : tk'.time = tr.lastTime)
    (hbody : LegalTickBody P U (tr.preConfig P) tk') :
    LegalTrace P U (tr.replaceLast tk') := by
  cases tr with
  | first input tk0 =>
    exact ⟨htime.trans h.1, hbody⟩
  | snoc prev tk =>
    rw [Trace.preConfig_snoc] at hbody
    exact ⟨h.1, htime ▸ h.2.1, htime ▸ h.2.2.1, hbody⟩

/-- Set of processes crashed by configuration `cfg`. -/
def crashedSet (cfg : Config n S M) : Finset (Fin n) :=
  Finset.univ.filter (fun i => cfg.alive i = false)

theorem mem_crashedSet {cfg : Config n S M} {i : Fin n} :
    i ∈ crashedSet cfg ↔ cfg.alive i = false := by
  simp [crashedSet]

/-- Messages on wire `(u, q)` remaining from strictly before `tr`'s final tick. -/
def oldQueue (P : LocalProgram n S M) (tr : Trace n) (u q : Fin n) : List (QueuedMsg M) :=
  ((tr.preConfig P).queues u q).drop (tr.lastTick.deliv u q)

/-- Fresh messages on wire `(u, q)` sent during `tr`'s final tick at time `tr.lastTime`. -/
def freshQueue (P : LocalProgram n S M) (tr : Trace n) (u q : Fin n) : List (QueuedMsg M) :=
  ((procEmitted P (tr.preConfig P) tr.lastTick u).filter (fun m => decide (m.dst = q))).map
    (fun m => ⟨tr.lastTime, m.payload⟩)

theorem config_queues_eq_old_append_fresh (P : LocalProgram n S M) (tr : Trace n) (u q : Fin n) :
    (tr.config P).queues u q = oldQueue P tr u q ++ freshQueue P tr u q := by
  rw [Trace.config_eq_applyTick]
  simp only [applyTick, oldQueue, freshQueue, Trace.lastTick_time]

/-- All queued messages in `cfg` were sent at or before time `t`. -/
def QueuesBefore (t : ℝ) (cfg : Config n S M) : Prop :=
  ∀ u q, ∀ m ∈ cfg.queues u q, m.sendTime ≤ t

/-- All queued messages in `cfg` were sent strictly before time `t`. -/
def QueuesStrictBefore (t : ℝ) (cfg : Config n S M) : Prop :=
  ∀ u q, ∀ m ∈ cfg.queues u q, m.sendTime < t

/-- All queued messages in `cfg` were sent at or after time `t`. -/
def QueuesAfter (t : ℝ) (cfg : Config n S M) : Prop :=
  ∀ u q, ∀ m ∈ cfg.queues u q, t ≤ m.sendTime

theorem applyTick_queuesBefore (P : LocalProgram n S M) (k : ℕ) (cfg : Config n S M)
    (tk : TickSpec n) {t : ℝ} (hpre : QueuesBefore t cfg) (ht : t ≤ tk.time) :
    QueuesBefore tk.time (applyTick P k cfg tk) := by
  intro u q m hm
  simp only [applyTick, List.mem_append, List.mem_map] at hm
  rcases hm with hold | ⟨outMsg, _, rfl⟩
  · exact le_trans (hpre u q m (mem_of_mem_drop hold)) ht
  · exact le_refl _

theorem legalTrace_queuesBefore {P : LocalProgram n S M} {U : UncertaintyParams} {tr : Trace n}
    (h : LegalTrace P U tr) : QueuesBefore tr.lastTime (tr.config P) := by
  induction tr with
  | first input tk0 =>
    intro u q m hm
    simp only [Trace.config, applyTick, initConfig, List.drop_nil, List.nil_append, List.mem_map] at hm
    rcases hm with ⟨outMsg, _, rfl⟩
    exact le_refl _
  | snoc prev tk ih =>
    have hprev := ih h.1
    have hle : prev.lastTime ≤ tk.time := by linarith [h.2.1, U.ha]
    exact applyTick_queuesBefore P (prev.lastTickIdx + 1) (prev.config P) tk hprev hle

theorem legalTrace_preConfig_queuesStrictBefore {P : LocalProgram n S M} {U : UncertaintyParams}
    {tr : Trace n} (h : LegalTrace P U tr) :
    QueuesStrictBefore tr.lastTime (tr.preConfig P) := by
  cases tr with
  | first input tk0 =>
    intro u q m hm
    simp [Trace.preConfig, initConfig] at hm
  | snoc prev tk =>
    rw [Trace.preConfig_snoc]
    intro u q m hm
    have hle := legalTrace_queuesBefore h.1 u q m hm
    change m.sendTime < tk.time
    linarith [h.2.1, U.ha]

theorem oldQueue_sendTime_lt {P : LocalProgram n S M} {U : UncertaintyParams} {tr : Trace n}
    (h : LegalTrace P U tr) (u q : Fin n) {m : QueuedMsg M} (hm : m ∈ oldQueue P tr u q) :
    m.sendTime < tr.lastTime :=
  legalTrace_preConfig_queuesStrictBefore h u q m (mem_of_mem_drop hm)

theorem freshQueue_sendTime_eq (P : LocalProgram n S M) (tr : Trace n) (u q : Fin n)
    {m : QueuedMsg M} (hm : m ∈ freshQueue P tr u q) :
    m.sendTime = tr.lastTime := by
  simp only [freshQueue, List.mem_map] at hm
  rcases hm with ⟨_, _, rfl⟩
  rfl

theorem applyTick_queuesAfter (P : LocalProgram n S M) (k : ℕ) (cfg : Config n S M)
    (tk : TickSpec n) {t : ℝ} (hpre : QueuesAfter t cfg) (ht : t ≤ tk.time) :
    QueuesAfter t (applyTick P k cfg tk) := by
  intro u q m hm
  simp only [applyTick, List.mem_append, List.mem_map] at hm
  rcases hm with hold | ⟨_, _, rfl⟩
  · exact hpre u q m (mem_of_mem_drop hold)
  · exact ht

/-- Canonical failure-free tick delivering every message currently queued on every channel. -/
def drainTick (cfg : Config n S M) (t : ℝ) : TickSpec n where
  time := t
  deliv u q := (cfg.queues u q).length
  act _ := .step

theorem legalTickBody_drainTick (P : LocalProgram n S M) (U : UncertaintyParams)
    (cfg : Config n S M) {prevTime t : ℝ} (hpre : QueuesBefore prevTime cfg) (hlt : prevTime < t) :
    LegalTickBody P U cfg (drainTick cfg t) where
  deliv_le _ _ := le_refl _
  recv_strict u q m hm := lt_of_le_of_lt (hpre u q m (mem_of_mem_take hm)) hlt
  delay_bound u q m hm := by
    simp [drainTick] at hm
  crash_le _ _ _ hact := by
    simp [drainTick] at hact

/-- Iterate `k` failure-free fast drain ticks (gap `a`, draining all queues). -/
def iterFastDrain (P : LocalProgram n S M) (U : UncertaintyParams) (tr : Trace n) :
    ℕ → Trace n
  | 0 => tr
  | k + 1 =>
    let prev := iterFastDrain P U tr k
    .snoc prev (drainTick (prev.config P) (prev.lastTime + U.a))

/-- Iterate `k` failure-free slow drain ticks (gap `b`, draining all queues). -/
def iterSlowDrain (P : LocalProgram n S M) (U : UncertaintyParams) (tr : Trace n) :
    ℕ → Trace n
  | 0 => tr
  | k + 1 =>
    let prev := iterSlowDrain P U tr k
    .snoc prev (drainTick (prev.config P) (prev.lastTime + U.b))

theorem iterFastDrain_lastTime (P : LocalProgram n S M) (U : UncertaintyParams)
    (tr : Trace n) (k : ℕ) :
    (iterFastDrain P U tr k).lastTime = tr.lastTime + (k : ℝ) * U.a := by
  induction k with
  | zero => simp [iterFastDrain]
  | succ k ih =>
    change (iterFastDrain P U tr k).lastTime + U.a = _
    rw [ih]
    push_cast
    ring

theorem iterSlowDrain_lastTime (P : LocalProgram n S M) (U : UncertaintyParams)
    (tr : Trace n) (k : ℕ) :
    (iterSlowDrain P U tr k).lastTime = tr.lastTime + (k : ℝ) * U.b := by
  induction k with
  | zero => simp [iterSlowDrain]
  | succ k ih =>
    change (iterSlowDrain P U tr k).lastTime + U.b = _
    rw [ih]
    push_cast
    ring

theorem iterSlowDrain_lastTickIdx (P : LocalProgram n S M) (U : UncertaintyParams)
    (tr : Trace n) (k : ℕ) :
    (iterSlowDrain P U tr k).lastTickIdx = tr.lastTickIdx + k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [iterSlowDrain, Trace.lastTickIdx, ih]
    omega

theorem iterSlowDrain_legal {P : LocalProgram n S M} {U : UncertaintyParams} {tr : Trace n}
    (h : LegalTrace P U tr) (k : ℕ) : LegalTrace P U (iterSlowDrain P U tr k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    refine ⟨ih, ?_, ?_, ?_⟩
    · change _ + U.a ≤ _ + U.b
      linarith [U.hab]
    · rfl
    exact legalTickBody_drainTick P U _ (legalTrace_queuesBefore ih) (by linarith [U.hb])

theorem iterSlowDrain_alive (P : LocalProgram n S M) (U : UncertaintyParams)
    (tr : Trace n) (k : ℕ) :
    ((iterSlowDrain P U tr k).config P).alive = (tr.config P).alive := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [iterSlowDrain, Trace.config]
    rw [applyTick_alive_eq_of_step _ _ _ _ (fun _ => rfl), ih]

theorem iterSlowDrain_crashedSet (P : LocalProgram n S M) (U : UncertaintyParams)
    (tr : Trace n) (k : ℕ) :
    crashedSet ((iterSlowDrain P U tr k).config P) = crashedSet (tr.config P) := by
  ext i
  simp [mem_crashedSet, iterSlowDrain_alive]

/-! ## Section 3: Consensus Specification and Failure-Free Fast Extensions -/

/-- Consensus with up to `f` crashes and strict decision deadline `(f - 1) * d + (b / a) * d`:
    * `agreement`: surviving processes in any legal `≤ f`-fault trace agree on latched values;
    * `validity`: failure-free uniform-input legal traces decide the unanimous input;
    * `termination`: once a legal `≤ f`-fault trace reaches `strictDeadline U f`, every alive
      process has already latched a decision strictly before `strictDeadline U f`. -/
structure Solves (P : LocalProgram n S M) (U : UncertaintyParams) (f : ℕ) : Prop where
  agreement : ∀ (tr : Trace n), LegalTrace P U tr → (crashedSet (tr.config P)).card ≤ f →
    ∀ i j d₁ d₂,
      (tr.config P).alive i = true → (tr.config P).alive j = true →
      ((tr.config P).loc i).latched = some d₁ →
      ((tr.config P).loc j).latched = some d₂ →
      d₁.value = d₂.value
  validity : ∀ (tr : Trace n) (v : Bool),
    LegalTrace P U tr →
    (∀ i, tr.input i = v) →
    (∀ i, (tr.config P).alive i = true) →
    ∀ i d, ((tr.config P).loc i).latched = some d → d.value = v
  termination : ∀ (tr : Trace n),
    LegalTrace P U tr → (crashedSet (tr.config P)).card ≤ f →
    strictDeadline U f ≤ tr.lastTime →
    ∀ i, (tr.config P).alive i = true →
      ∃ d, ((tr.config P).loc i).latched = some d ∧ d.time < strictDeadline U f

/-- Finite legal failure-free fast extension (all added ticks have gap `a` and no crashes). -/
inductive FastFFExt (P : LocalProgram n S M) (U : UncertaintyParams) :
    Trace n → Trace n → Prop where
  | refl (tr : Trace n) : FastFFExt P U tr tr
  | step {base mid : Trace n} {tk : TickSpec n} :
      FastFFExt P U base mid →
      tk.time = mid.lastTime + U.a →
      (∀ i, tk.act i = .step) →
      LegalTickBody P U (mid.config P) tk →
      FastFFExt P U base (.snoc mid tk)

theorem FastFFExt.trans {P : LocalProgram n S M} {U : UncertaintyParams}
    {a b c : Trace n} (h₁ : FastFFExt P U a b) (h₂ : FastFFExt P U b c) :
    FastFFExt P U a c := by
  induction h₂ with
  | refl => exact h₁
  | step _ htime hact hbody ih => exact .step ih htime hact hbody

theorem FastFFExt.legal {P : LocalProgram n S M} {U : UncertaintyParams}
    {base ext : Trace n} (hL : LegalTrace P U base) (hext : FastFFExt P U base ext) :
    LegalTrace P U ext := by
  induction hext with
  | refl => exact hL
  | step _ htime _ hbody ih =>
    exact ⟨ih, by linarith, by linarith [U.hab], hbody⟩

theorem FastFFExt.alive_eq {P : LocalProgram n S M} {U : UncertaintyParams}
    {base ext : Trace n} (hext : FastFFExt P U base ext) :
    (ext.config P).alive = (base.config P).alive := by
  induction hext with
  | refl => rfl
  | step _ _ hact _ ih =>
    simp only [Trace.config]
    rw [applyTick_alive_eq_of_step _ _ _ _ hact, ih]

theorem FastFFExt.crashedSet_eq {P : LocalProgram n S M} {U : UncertaintyParams}
    {base ext : Trace n} (hext : FastFFExt P U base ext) :
    crashedSet (ext.config P) = crashedSet (base.config P) := by
  ext i
  simp [mem_crashedSet, hext.alive_eq]

theorem FastFFExt.input_eq {P : LocalProgram n S M} {U : UncertaintyParams}
    {base ext : Trace n} (hext : FastFFExt P U base ext) :
    ext.input = base.input := by
  induction hext with
  | refl => rfl
  | step _ _ _ _ ih => exact ih

theorem FastFFExt.latched_some {P : LocalProgram n S M} {U : UncertaintyParams}
    {base ext : Trace n} (hext : FastFFExt P U base ext) {i : Fin n} {d : DecisionRecord}
    (h : ((base.config P).loc i).latched = some d) :
    ((ext.config P).loc i).latched = some d := by
  induction hext with
  | refl => exact h
  | step _ _ _ _ ih => exact applyTick_latched_some P _ _ _ ih

theorem fastFFExt_iterFastDrain {P : LocalProgram n S M} {U : UncertaintyParams}
    {tr : Trace n} (hL : LegalTrace P U tr) (k : ℕ) :
    FastFFExt P U tr (iterFastDrain P U tr k) := by
  induction k with
  | zero => exact .refl tr
  | succ k ih =>
    have hLprev := ih.legal hL
    exact .step ih rfl (fun _ => rfl)
      (legalTickBody_drainTick P U _ (legalTrace_queuesBefore hLprev) (by linarith [U.ha]))

theorem exists_fastFFExt_ge {P : LocalProgram n S M} {U : UncertaintyParams}
    {tr : Trace n} (hL : LegalTrace P U tr) (T : ℝ) :
    ∃ ext, FastFFExt P U tr ext ∧ T ≤ ext.lastTime := by
  obtain ⟨N, hN⟩ := exists_nat_mul_ge U.ha tr.lastTime T
  refine ⟨iterFastDrain P U tr N, fastFFExt_iterFastDrain hL N, ?_⟩
  rw [iterFastDrain_lastTime]
  exact hN

theorem FastFFExt.eq_or_first_step {P : LocalProgram n S M} {U : UncertaintyParams}
    {base ext : Trace n} (hext : FastFFExt P U base ext) :
    ext = base ∨
      ∃ tk : TickSpec n,
        tk.time = base.lastTime + U.a ∧
        (∀ i, tk.act i = .step) ∧
        LegalTickBody P U (base.config P) tk ∧
        FastFFExt P U (.snoc base tk) ext := by
  induction hext with
  | refl => exact Or.inl rfl
  | @step mid tk _ htime hact hbody ih =>
    rcases ih with rfl | ⟨tk1, ht1, ha1, hb1, hext1⟩
    · exact Or.inr ⟨tk, htime, hact, hbody, .refl _⟩
    · exact Or.inr ⟨tk1, ht1, ha1, hb1, .step hext1 htime hact hbody⟩

/-! ## Section 4: Synchronized-Cut Indistinguishability and Constructive Retiming Replay -/

/-- Synchronized cut indistinguishability between two legal traces `A` and `B` away from an
    exceptional fault set `F` of size `≤ f`. -/
structure CutIndist (P : LocalProgram n S M) (U : UncertaintyParams) (f : ℕ)
    (A B : Trace n) (F : Finset (Fin n)) : Prop where
  legalA : LegalTrace P U A
  legalB : LegalTrace P U B
  sameIdx : A.lastTickIdx = B.lastTickIdx
  sameTime : A.lastTime = B.lastTime
  card_le : F.card ≤ f
  crashedA_sub : ∀ i, (A.config P).alive i = false → i ∈ F
  crashedB_sub : ∀ i, (B.config P).alive i = false → i ∈ F
  loc_eq : ∀ q, q ∉ F → (A.config P).loc q = (B.config P).loc q
  old_eq : ∀ u q, q ∉ F → oldQueue P A u q = oldQueue P B u q
  fresh_eq : ∀ u q, u ∉ F → q ∉ F → freshQueue P A u q = freshQueue P B u q

/-- Modify a tick so every member of `F` takes a crash transition with empty send prefix `[]`. -/
def crashFTick (F : Finset (Fin n)) (tk : TickSpec n) : TickSpec n where
  time := tk.time
  deliv := tk.deliv
  act i := if i ∈ F then .crash 0 else tk.act i

/-- Modify the final tick of `tr` so every still-active member of `F` crashes with empty sends. -/
def crashFAtLast (F : Finset (Fin n)) (tr : Trace n) : Trace n :=
  tr.replaceLast (crashFTick F tr.lastTick)

@[simp] theorem crashFAtLast_idx (tr : Trace n) (F : Finset (Fin n)) :
    (crashFAtLast F tr).lastTickIdx = tr.lastTickIdx := by cases tr <;> rfl

@[simp] theorem crashFAtLast_time (tr : Trace n) (F : Finset (Fin n)) :
    (crashFAtLast F tr).lastTime = tr.lastTime := by cases tr <;> rfl

theorem legalTrace_crashFAtLast {P : LocalProgram n S M} {U : UncertaintyParams}
    {tr : Trace n} (h : LegalTrace P U tr) (F : Finset (Fin n)) :
    LegalTrace P U (crashFAtLast F tr) := by
  apply legalTrace_replaceLast h (by simp [crashFTick])
  have hb := h.lastTickBody
  refine ⟨hb.deliv_le, hb.recv_strict, hb.delay_bound, ?_⟩
  intro i prefLen halive hact
  simp only [crashFTick] at hact
  by_cases hi : i ∈ F
  · simp only [hi, ite_true] at hact
    cases hact
    exact Nat.zero_le _
  · simp only [hi, ite_false] at hact
    exact hb.crash_le i prefLen halive hact

theorem crashFAtLast_alive {P : LocalProgram n S M} {tr : Trace n} {F : Finset (Fin n)}
    (hsub : ∀ i, (tr.config P).alive i = false → i ∈ F) (i : Fin n) :
    ((crashFAtLast F tr).config P).alive i = decide (i ∉ F) := by
  rw [crashFAtLast, Trace.config_replaceLast]
  simp only [applyTick, crashFTick]
  by_cases hi : i ∈ F
  · simp only [hi, ite_true, not_true_eq_false, decide_false]
    cases (tr.preConfig P).alive i <;> rfl
  · simp only [hi, ite_false, not_false_eq_true, decide_true]
    have halive : (tr.config P).alive i = true := by
      cases hc : (tr.config P).alive i
      · exact False.elim (hi (hsub i hc))
      · rfl
    rw [Trace.config_eq_applyTick] at halive
    simpa [applyTick] using halive

theorem crashFAtLast_crashedSet {P : LocalProgram n S M} {tr : Trace n} {F : Finset (Fin n)}
    (hsub : ∀ i, (tr.config P).alive i = false → i ∈ F) :
    crashedSet ((crashFAtLast F tr).config P) = F := by
  ext i
  rw [mem_crashedSet, crashFAtLast_alive hsub]
  by_cases hi : i ∈ F <;> simp [hi]

theorem crashFAtLast_loc_outsider (P : LocalProgram n S M) (tr : Trace n)
    {F : Finset (Fin n)} {q : Fin n} (hq : q ∉ F) :
    ((crashFAtLast F tr).config P).loc q = (tr.config P).loc q := by
  rw [crashFAtLast, Trace.config_replaceLast, Trace.config_eq_applyTick]
  simp [applyTick, crashFTick, hq, procTickOutput]

theorem crashFAtLast_queues_from_F (P : LocalProgram n S M) (tr : Trace n)
    {F : Finset (Fin n)} {u : Fin n} (hu : u ∈ F) (q : Fin n) :
    ((crashFAtLast F tr).config P).queues u q = oldQueue P tr u q := by
  rw [crashFAtLast, Trace.config_replaceLast]
  simp only [applyTick, crashFTick, oldQueue, procEmitted, hu, ite_true]
  cases (tr.preConfig P).alive u <;> simp [List.take]

theorem crashFAtLast_queues_from_outsider (P : LocalProgram n S M) (tr : Trace n)
    {F : Finset (Fin n)} {u : Fin n} (hu : u ∉ F) (q : Fin n) :
    ((crashFAtLast F tr).config P).queues u q = (tr.config P).queues u q := by
  rw [crashFAtLast, Trace.config_replaceLast, Trace.config_eq_applyTick]
  simp [applyTick, crashFTick, hu, procEmitted, procTickOutput]

/-- Compression relation between a queued message `mS` in the slow suffix and its counterpart `mR`
    in the fast replay: messages at/before `cut` keep exact send times, while messages sent strictly
    after `cut` scale their elapsed send time by `a / b`. -/
def RetimedMsg (U : UncertaintyParams) (cut : ℝ) (mS mR : QueuedMsg M) : Prop :=
  mR.payload = mS.payload ∧
  ((mS.sendTime ≤ cut ∧ mR.sendTime = mS.sendTime) ∨
   (cut < mS.sendTime ∧ mR.sendTime - cut = (U.a / U.b) * (mS.sendTime - cut)))

/-- Delay legality is preserved under `(a / b)`-compression about `cut`. -/
theorem retimedMsg_delay_legal {U : UncertaintyParams} {cut tS tR : ℝ}
    {mS mR : QueuedMsg M} (hret : RetimedMsg U cut mS mR)
    (hle : tR ≤ tS)
    (ht : tR - cut = (U.a / U.b) * (tS - cut))
    (hS : tS < mS.sendTime + U.d) :
    tR < mR.sendTime + U.d := by
  rcases hret.2 with ⟨_, hEq⟩ | ⟨_, hScale⟩
  · linarith
  · have hne : U.b ≠ 0 := ne_of_gt U.hb
    have hdiff : U.b * (tR - mR.sendTime) = U.a * (tS - mS.sendTime) := by
      have h1 : tR - mR.sendTime = (U.a / U.b) * (tS - mS.sendTime) := by linarith
      rw [h1]
      field_simp
    have hlt : U.b * (tR - mR.sendTime) < U.b * U.d := by
      rw [hdiff]
      by_cases hsign : tS - mS.sendTime ≤ 0
      · have h1 : U.a * (tS - mS.sendTime) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (le_of_lt U.ha) hsign
        have h2 : 0 < U.b * U.d := mul_pos U.hb U.hd
        linarith
      · push Not at hsign
        have h1 : U.a * (tS - mS.sendTime) ≤ U.b * (tS - mS.sendTime) :=
          mul_le_mul_of_nonneg_right U.hab (le_of_lt hsign)
        have h2 : U.b * (tS - mS.sendTime) < U.b * U.d :=
          mul_lt_mul_of_pos_left (by linarith) U.hb
        linarith
    have hlt' : tR - mR.sendTime < U.d := lt_of_mul_lt_mul_left hlt (le_of_lt U.hb)
    linarith

/-- Inductive replay invariant coupling a slow crashed-`F` trace `S` and a revived fast trace `R`
    at `r` steps past `cut`. -/
structure ReplayInv (P : LocalProgram n S M) (U : UncertaintyParams)
    (F : Finset (Fin n)) (cut : ℝ) (S R : Trace n) : Prop where
  sameIdx : S.lastTickIdx = R.lastTickIdx
  deadF_S : ∀ i ∈ F, (S.config P).alive i = false
  aliveOut_S : ∀ q, q ∉ F → (S.config P).alive q = true
  aliveOut_R : ∀ q, q ∉ F → (R.config P).alive q = true
  state_eq : ∀ q, q ∉ F → ((R.config P).loc q).state = ((S.config P).loc q).state
  latched_eq : ∀ q, q ∉ F →
    ((R.config P).loc q).latched.map DecisionRecord.value =
      ((S.config P).loc q).latched.map DecisionRecord.value
  queues_out : ∀ u q, u ∉ F → q ∉ F →
    List.Forall₂ (RetimedMsg U cut) ((S.config P).queues u q) ((R.config P).queues u q)
  queues_fromF : ∀ u q, u ∈ F → q ∉ F →
    ∃ pref extra,
      (R.config P).queues u q = pref ++ extra ∧
      List.Forall₂ (RetimedMsg U cut) ((S.config P).queues u q) pref ∧
      ∀ m ∈ extra, cut ≤ m.sendTime

/-- Base invariant at `cut` between `crashFAtLast F A` and `A`. -/
theorem replayInv_base_left {P : LocalProgram n S M} {U : UncertaintyParams} {f : ℕ}
    {A B : Trace n} {F : Finset (Fin n)} (h : CutIndist P U f A B F) :
    ReplayInv P U F A.lastTime (crashFAtLast F A) A where
  sameIdx := crashFAtLast_idx A F
  deadF_S i hi := by
    rw [crashFAtLast_alive h.crashedA_sub]
    simp [hi]
  aliveOut_S q hq := by
    rw [crashFAtLast_alive h.crashedA_sub]
    simp [hq]
  aliveOut_R q hq := by
    cases ha : (A.config P).alive q
    · exact False.elim (hq (h.crashedA_sub q ha))
    · rfl
  state_eq q hq := by
    rw [crashFAtLast_loc_outsider P A hq]
  latched_eq q hq := by
    rw [crashFAtLast_loc_outsider P A hq]
  queues_out u q hu _ := by
    rw [crashFAtLast_queues_from_outsider P A hu]
    apply forall₂_refl_of_mem
    intro m hm
    exact ⟨rfl, Or.inl ⟨legalTrace_queuesBefore h.legalA u q m hm, rfl⟩⟩
  queues_fromF u q hu _ := by
    refine ⟨oldQueue P A u q, freshQueue P A u q,
      config_queues_eq_old_append_fresh P A u q, ?_, ?_⟩
    · rw [crashFAtLast_queues_from_F P A hu]
      apply forall₂_refl_of_mem
      intro m hm
      exact ⟨rfl, Or.inl ⟨le_of_lt (oldQueue_sendTime_lt h.legalA u q hm), rfl⟩⟩
    · intro m hm
      rw [freshQueue_sendTime_eq P A u q hm]

/-- Base invariant at `cut` between `crashFAtLast F A` and `B`. -/
theorem replayInv_base_right {P : LocalProgram n S M} {U : UncertaintyParams} {f : ℕ}
    {A B : Trace n} {F : Finset (Fin n)} (h : CutIndist P U f A B F) :
    ReplayInv P U F A.lastTime (crashFAtLast F A) B where
  sameIdx := (crashFAtLast_idx A F).trans h.sameIdx
  deadF_S i hi := by
    rw [crashFAtLast_alive h.crashedA_sub]
    simp [hi]
  aliveOut_S q hq := by
    rw [crashFAtLast_alive h.crashedA_sub]
    simp [hq]
  aliveOut_R q hq := by
    cases hb : (B.config P).alive q
    · exact False.elim (hq (h.crashedB_sub q hb))
    · rfl
  state_eq q hq := by
    rw [crashFAtLast_loc_outsider P A hq, h.loc_eq q hq]
  latched_eq q hq := by
    rw [crashFAtLast_loc_outsider P A hq, h.loc_eq q hq]
  queues_out u q hu hq := by
    rw [crashFAtLast_queues_from_outsider P A hu]
    have hqeq : (A.config P).queues u q = (B.config P).queues u q := by
      rw [config_queues_eq_old_append_fresh, config_queues_eq_old_append_fresh,
        h.old_eq u q hq, h.fresh_eq u q hu hq]
    rw [hqeq]
    apply forall₂_refl_of_mem
    intro m hm
    have hle : m.sendTime ≤ B.lastTime := legalTrace_queuesBefore h.legalB u q m hm
    exact ⟨rfl, Or.inl ⟨h.sameTime ▸ hle, rfl⟩⟩
  queues_fromF u q hu hq := by
    refine ⟨oldQueue P B u q, freshQueue P B u q,
      config_queues_eq_old_append_fresh P B u q, ?_, ?_⟩
    · rw [crashFAtLast_queues_from_F P A hu, h.old_eq u q hq]
      apply forall₂_refl_of_mem
      intro m hm
      have hlt : m.sendTime < B.lastTime := oldQueue_sendTime_lt h.legalB u q hm
      exact ⟨rfl, Or.inl ⟨le_of_lt (h.sameTime ▸ hlt), rfl⟩⟩
    · intro m hm
      rw [freshQueue_sendTime_eq P B u q hm, ← h.sameTime]

/-- Fast replay tick corresponding to slow tick `tkS`: drain all wires into `F`, and mirror
    `tkS`'s delivery counts on all wires into outsiders. -/
def replayTickSpec (P : LocalProgram n S M) (U : UncertaintyParams)
    (F : Finset (Fin n)) (R : Trace n) (tkS : TickSpec n) : TickSpec n where
  time := R.lastTime + U.a
  deliv u q :=
    if q ∈ F then
      ((R.config P).queues u q).length
    else
      tkS.deliv u q
  act _ := .step

/-- One-tick constructive replay step preserving legality and `ReplayInv` strictly before `cut + d`. -/
theorem replayOneTick {P : LocalProgram n S M} {U : UncertaintyParams}
    {F : Finset (Fin n)} {cut : ℝ} {r : ℕ} {S R : Trace n} {tkS : TickSpec n}
    (hInv : ReplayInv P U F cut S R)
    (hLR : LegalTrace P U R)
    (hStime : S.lastTime = cut + (r : ℝ) * U.b)
    (hRtime : R.lastTime = cut + (r : ℝ) * U.a)
    (htkStime : tkS.time = S.lastTime + U.b)
    (htkSact : ∀ i, tkS.act i = .step)
    (htkSbody : LegalTickBody P U (S.config P) tkS)
    (hbefore : cut + ((r + 1 : ℕ) : ℝ) * U.a < cut + U.d) :
    let tkR := replayTickSpec P U F R tkS
    LegalTickBody P U (R.config P) tkR ∧
    ReplayInv P U F cut (.snoc S tkS) (.snoc R tkR) := by
  intro tkR
  have htkRtime : tkR.time = cut + ((r + 1 : ℕ) : ℝ) * U.a := by
    simp only [tkR, replayTickSpec, hRtime]
    push_cast
    ring
  have htkStime' : tkS.time = cut + ((r + 1 : ℕ) : ℝ) * U.b := by
    rw [htkStime, hStime]
    push_cast
    ring
  have hle_time : tkR.time ≤ tkS.time := by
    rw [htkRtime, htkStime']
    have hnonneg : (0 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left U.hab hnonneg
    linarith
  have hscale_time : tkR.time - cut = (U.a / U.b) * (tkS.time - cut) := by
    rw [htkRtime, htkStime']
    have hne : U.b ≠ 0 := ne_of_gt U.hb
    field_simp
    ring
  have hbodyR : LegalTickBody P U (R.config P) tkR := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u q
      simp only [tkR, replayTickSpec]
      by_cases hq : q ∈ F
      · simp [hq]
      · simp only [hq, ite_false]
        by_cases hu : u ∈ F
        · obtain ⟨pref, extra, hqR, hF2, _⟩ := hInv.queues_fromF u q hu hq
          rw [hqR, List.length_append, ← forall₂_length hF2]
          exact le_trans (htkSbody.deliv_le u q) (Nat.le_add_right _ _)
        · rw [← forall₂_length (hInv.queues_out u q hu hq)]
          exact htkSbody.deliv_le u q
    · intro u q m hm
      have hle := legalTrace_queuesBefore hLR u q m (mem_of_mem_take hm)
      have : tkR.time = R.lastTime + U.a := rfl
      linarith [U.ha]
    · intro u q m hm
      simp only [tkR, replayTickSpec] at hm
      by_cases hq : q ∈ F
      · simp only [hq, ite_true, drop_self_length] at hm
        cases hm
      · simp only [hq, ite_false] at hm
        by_cases hu : u ∈ F
        · obtain ⟨pref, extra, hqR, hF2, hextra⟩ := hInv.queues_fromF u q hu hq
          have hdeliv_le : tkS.deliv u q ≤ pref.length := by
            rw [← forall₂_length hF2]
            exact htkSbody.deliv_le u q
          rw [hqR, drop_append_le pref extra hdeliv_le, List.mem_append] at hm
          rcases hm with hpref | hex
          · obtain ⟨mS, hmS, hret⟩ :=
              forall₂_mem_right (forall₂_drop hF2 (tkS.deliv u q)) hpref
            exact retimedMsg_delay_legal hret hle_time hscale_time
              (htkSbody.delay_bound u q mS hmS)
          · have hcut : cut ≤ m.sendTime := hextra m hex
            linarith [htkRtime, hbefore]
        · obtain ⟨mS, hmS, hret⟩ :=
            forall₂_mem_right (forall₂_drop (hInv.queues_out u q hu hq) (tkS.deliv u q)) hm
          exact retimedMsg_delay_legal hret hle_time hscale_time
            (htkSbody.delay_bound u q mS hmS)
    · intro i prefLen _ hact
      simp [tkR, replayTickSpec] at hact
  -- Delivered inboxes and local outputs match on all outsiders
  have hinbox_eq : ∀ q, q ∉ F →
      deliveredInbox (R.config P) tkR.deliv q = deliveredInbox (S.config P) tkS.deliv q := by
    intro q hq
    unfold deliveredInbox
    apply concatMap_congr
    intro u _
    simp only [tkR, replayTickSpec, hq, ite_false]
    by_cases hu : u ∈ F
    · obtain ⟨pref, extra, hqR, hF2, _⟩ := hInv.queues_fromF u q hu hq
      have hdeliv_le : tkS.deliv u q ≤ pref.length := by
        rw [← forall₂_length hF2]
        exact htkSbody.deliv_le u q
      rw [hqR, take_append_le pref extra hdeliv_le]
      exact (forall₂_map_eq (forall₂_take hF2 (tkS.deliv u q))
        (fun x y hxy => by simp [hxy.1])).symm
    · exact (forall₂_map_eq (forall₂_take (hInv.queues_out u q hu hq) (tkS.deliv u q))
        (fun x y hxy => by simp [hxy.1])).symm
  have hout_eq : ∀ q, q ∉ F →
      procTickOutput P (R.config P) tkR q = procTickOutput P (S.config P) tkS q := by
    intro q hq
    simp only [procTickOutput, hInv.state_eq q hq, hinbox_eq q hq]
  have hemit_out : ∀ u, u ∉ F →
      procEmitted P (R.config P) tkR u = procEmitted P (S.config P) tkS u := by
    intro u hu
    simp only [procEmitted, hInv.aliveOut_R u hu, hInv.aliveOut_S u hu, ite_true,
      htkSact u, hout_eq u hu]
    rfl
  refine ⟨hbodyR, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Trace.lastTickIdx, hInv.sameIdx]
  · intro i hi
    simp only [Trace.config]
    exact applyTick_alive_false_of_false P _ _ _ (hInv.deadF_S i hi)
  · intro q hq
    simp only [Trace.config]
    rw [applyTick_alive_eq_of_step _ _ _ _ htkSact]
    exact hInv.aliveOut_S q hq
  · intro q hq
    simp only [Trace.config]
    rw [applyTick_alive_eq_of_step _ _ _ _ (fun _ => rfl)]
    exact hInv.aliveOut_R q hq
  · intro q hq
    simp only [Trace.config, applyTick, hInv.aliveOut_R q hq, hInv.aliveOut_S q hq,
      ite_true, htkSact q, hout_eq q hq]
    rfl
  · intro q hq
    simp only [Trace.config, applyTick, hInv.aliveOut_R q hq, hInv.aliveOut_S q hq,
      ite_true, htkSact q, hout_eq q hq]
    exact updateLatched_map_val_congr (hInv.latched_eq q hq)
  · intro u q hu hq
    simp only [Trace.config, applyTick, tkR, replayTickSpec, hq, ite_false]
    apply forall₂_append
    · exact forall₂_drop (hInv.queues_out u q hu hq) (tkS.deliv u q)
    · change List.Forall₂ (RetimedMsg U cut)
        (((procEmitted P (S.config P) tkS u).filter _).map
          (fun m => ⟨tkS.time, m.payload⟩))
        (((procEmitted P (R.config P) tkR u).filter _).map
          (fun m => ⟨tkR.time, m.payload⟩))
      rw [hemit_out u hu]
      apply forall₂_map_same_list
      intro x _
      refine ⟨rfl, Or.inr ⟨?_, hscale_time⟩⟩
      rw [htkStime']
      have hpos : 0 < ((r + 1 : ℕ) : ℝ) * U.b := by
        have h1 : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
        exact mul_pos h1 U.hb
      linarith
  · intro u q hu hq
    obtain ⟨pref, extra, hqR, hF2, hextra⟩ := hInv.queues_fromF u q hu hq
    have hdeliv_le : tkS.deliv u q ≤ pref.length := by
      rw [← forall₂_length hF2]
      exact htkSbody.deliv_le u q
    let freshR : List (QueuedMsg M) :=
      ((procEmitted P (R.config P) tkR u).filter (fun m => decide (m.dst = q))).map
        (fun m => ⟨tkR.time, m.payload⟩)
    refine ⟨pref.drop (tkS.deliv u q), extra ++ freshR, ?_, ?_, ?_⟩
    · simp only [Trace.config, applyTick, tkR, replayTickSpec, hq, ite_false]
      rw [hqR, drop_append_le pref extra hdeliv_le, List.append_assoc]
      rfl
    · simp only [Trace.config, applyTick, procEmitted, hInv.deadF_S u hu,
        Bool.false_eq_true, ite_false, List.filter_nil, List.map_nil, List.append_nil]
      exact forall₂_drop hF2 (tkS.deliv u q)
    · intro m hm
      rw [List.mem_append] at hm
      rcases hm with hex | hfr
      · exact hextra m hex
      · simp only [freshR, List.mem_map] at hfr
        rcases hfr with ⟨_, _, rfl⟩
        rw [htkRtime]
        have hpos : 0 ≤ ((r + 1 : ℕ) : ℝ) * U.a := by
          have ha0 : (0 : ℝ) ≤ U.a := le_of_lt U.ha
          positivity
        linarith

/-- `Nat`-indexed iteration of `replayOneTick` along `iterSlowDrain`. -/
theorem replayIterSlowDrain {P : LocalProgram n S M} {U : UncertaintyParams}
    {F : Finset (Fin n)} {S0 R0 : Trace n}
    (hInv0 : ReplayInv P U F S0.lastTime S0 R0)
    (hLS0 : LegalTrace P U S0)
    (hLR0 : LegalTrace P U R0)
    (hsameTime : S0.lastTime = R0.lastTime)
    (j : ℕ)
    (hbefore : S0.lastTime + (j : ℝ) * U.a < S0.lastTime + U.d) :
    ∃ Rj : Trace n,
      FastFFExt P U R0 Rj ∧
      Rj.lastTime = S0.lastTime + (j : ℝ) * U.a ∧
      ReplayInv P U F S0.lastTime (iterSlowDrain P U S0 j) Rj := by
  induction j with
  | zero =>
    exact ⟨R0, .refl R0, by simp [hsameTime], hInv0⟩
  | succ k ih =>
    have hbefore_k : S0.lastTime + (k : ℝ) * U.a < S0.lastTime + U.d := by
      have : (k : ℝ) * U.a < ((k + 1 : ℕ) : ℝ) * U.a := by
        push_cast
        linarith [U.ha]
      linarith
    obtain ⟨Rk, hextk, hRkTime, hInvk⟩ := ih hbefore_k
    have hLS_k := iterSlowDrain_legal hLS0 k
    have hLR_k := hextk.legal hLR0
    let tkS := drainTick ((iterSlowDrain P U S0 k).config P)
      ((iterSlowDrain P U S0 k).lastTime + U.b)
    have htkSbody : LegalTickBody P U ((iterSlowDrain P U S0 k).config P) tkS :=
      legalTickBody_drainTick P U _ (legalTrace_queuesBefore hLS_k) (by linarith [U.hb])
    have ⟨hbodyR, hInv_next⟩ := replayOneTick hInvk hLR_k
      (iterSlowDrain_lastTime P U S0 k) hRkTime rfl (fun _ => rfl) htkSbody hbefore
    let tkR := replayTickSpec P U F Rk tkS
    refine ⟨.snoc Rk tkR, .step hextk rfl (fun _ => rfl) hbodyR, ?_, hInv_next⟩
    change Rk.lastTime + U.a = _
    rw [hRkTime]
    push_cast
    ring

/-- Locate the exact slow-drain step where an initially undecided process first latches a decision. -/
theorem first_latched_step {P : LocalProgram n S M} {U : UncertaintyParams}
    {S0 : Trace n} {w : Fin n} {d : DecisionRecord}
    (hnone : ((S0.config P).loc w).latched = none)
    {N : ℕ}
    (hsome : (((iterSlowDrain P U S0 N).config P).loc w).latched = some d) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ N ∧
      (((iterSlowDrain P U S0 j).config P).loc w).latched = some d ∧
      d.time = S0.lastTime + (j : ℝ) * U.b := by
  induction N with
  | zero =>
    simp [iterSlowDrain, hnone] at hsome
  | succ k ih =>
    cases hprev : (((iterSlowDrain P U S0 k).config P).loc w).latched with
    | some d' =>
      have hkeep := applyTick_latched_some P
        ((iterSlowDrain P U S0 k).lastTickIdx + 1)
        ((iterSlowDrain P U S0 k).config P)
        (drainTick ((iterSlowDrain P U S0 k).config P) ((iterSlowDrain P U S0 k).lastTime + U.b))
        hprev
      simp only [iterSlowDrain, Trace.config] at hsome
      rw [hkeep] at hsome
      cases hsome
      obtain ⟨j, hj1, hjk, hlat, htime⟩ := ih hprev
      exact ⟨j, hj1, Nat.le_succ_of_le hjk, hlat, htime⟩
    | none =>
      refine ⟨k + 1, Nat.succ_le_succ (Nat.zero_le k), le_refl _, hsome, ?_⟩
      simp only [iterSlowDrain, Trace.config, applyTick] at hsome
      cases halive : ((iterSlowDrain P U S0 k).config P).alive w
      · simp [halive, hprev] at hsome
      · simp only [halive, ite_true, drainTick, hprev, updateLatched] at hsome
        let tk := drainTick ((iterSlowDrain P U S0 k).config P)
          ((iterSlowDrain P U S0 k).lastTime + U.b)
        change updateLatched none
          (procTickOutput P ((iterSlowDrain P U S0 k).config P) tk w).decision
          _ _ = some d at hsome
        cases hdec : (procTickOutput P ((iterSlowDrain P U S0 k).config P) tk w).decision with
        | none => simp [hdec, updateLatched] at hsome
        | some b =>
          simp only [hdec, updateLatched, Option.some.injEq] at hsome
          have ht := (congrArg DecisionRecord.time hsome).symm
          change d.time = (iterSlowDrain P U S0 k).lastTime + U.b at ht
          rw [ht, iterSlowDrain_lastTime]
          push_cast
          ring

/-- Critical synchronized-cut replay theorem: given two legal traces `A, B` at a common cut
    `≥ (f - 1) * d` satisfying `CutIndist` away from `F` (`|F| ≤ f`), construct legal
    failure-free fast extensions of both `A` and `B` in which a shared outsider `w ∉ F`
    decides the same Boolean value. -/
theorem synchronized_cut_replay {P : LocalProgram n S M} {U : UncertaintyParams} {f : ℕ}
    (hSolves : Solves P U f) (hfn : f < n)
    {A B : Trace n} {F : Finset (Fin n)}
    (hCut : CutIndist P U f A B F)
    (hcut_ge : ((f - 1 : ℕ) : ℝ) * U.d ≤ A.lastTime) :
    ∃ extA extB : Trace n, ∃ w : Fin n, ∃ v : Bool,
      w ∉ F ∧
      FastFFExt P U A extA ∧
      FastFFExt P U B extB ∧
      (extA.config P).alive w = true ∧
      (extB.config P).alive w = true ∧
      (∃ dA, ((extA.config P).loc w).latched = some dA ∧ dA.value = v) ∧
      (∃ dB, ((extB.config P).loc w).latched = some dB ∧ dB.value = v) := by
  obtain ⟨w, hwF⟩ := exists_outsider (lt_of_le_of_lt hCut.card_le hfn)
  let S0 := crashFAtLast F A
  have hLS0 : LegalTrace P U S0 := legalTrace_crashFAtLast hCut.legalA F
  have hInvA0 : ReplayInv P U F S0.lastTime S0 A := by simpa [S0] using replayInv_base_left hCut
  have hInvB0 : ReplayInv P U F S0.lastTime S0 B := by simpa [S0] using replayInv_base_right hCut
  have hS0time : S0.lastTime = A.lastTime := crashFAtLast_time A F
  cases hlat0 : ((S0.config P).loc w).latched with
  | some dec =>
    have hA_lat : ((A.config P).loc w).latched = some dec := by
      simpa [S0, crashFAtLast_loc_outsider P A hwF] using hlat0
    have hB_lat : ((B.config P).loc w).latched = some dec := by
      rw [← hCut.loc_eq w hwF]
      exact hA_lat
    exact ⟨A, B, w, dec.value, hwF, .refl A, .refl B,
      hInvA0.aliveOut_R w hwF, hInvB0.aliveOut_R w hwF,
      ⟨dec, hA_lat, rfl⟩, ⟨dec, hB_lat, rfl⟩⟩
  | none =>
    obtain ⟨N, hN⟩ := exists_nat_mul_ge U.hb S0.lastTime (strictDeadline U f)
    let SN := iterSlowDrain P U S0 N
    have hLSN : LegalTrace P U SN := iterSlowDrain_legal hLS0 N
    have hcardSN : (crashedSet (SN.config P)).card ≤ f := by
      rw [iterSlowDrain_crashedSet, crashFAtLast_crashedSet hCut.crashedA_sub]
      exact hCut.card_le
    have htimeSN : strictDeadline U f ≤ SN.lastTime := by
      rw [iterSlowDrain_lastTime]
      exact hN
    have haliveSN : (SN.config P).alive w = true := by
      rw [iterSlowDrain_alive]
      exact hInvA0.aliveOut_S w hwF
    obtain ⟨dec, hdec_lat, hdec_lt⟩ :=
      hSolves.termination SN hLSN hcardSN htimeSN w haliveSN
    obtain ⟨j, _, _, hj_lat, hj_time⟩ := first_latched_step hlat0 hdec_lat
    -- Elapsed time in slow continuation is `< (b / a) * d`, so compressed fast time is `< cut + d`
    have hjb_lt : (j : ℝ) * U.b < (U.b / U.a) * U.d := by
      have h1 : A.lastTime + (j : ℝ) * U.b < ((f - 1 : ℕ) : ℝ) * U.d + (U.b / U.a) * U.d := by
        simpa [strictDeadline, hS0time, hj_time] using hdec_lt
      linarith
    have hja_lt : (j : ℝ) * U.a < U.d := by
      have hmul : (j : ℝ) * U.b * U.a < (U.b / U.a) * U.d * U.a :=
        mul_lt_mul_of_pos_right hjb_lt U.ha
      have hrhs : (U.b / U.a) * U.d * U.a = U.b * U.d := by
        have hne : U.a ≠ 0 := ne_of_gt U.ha
        field_simp
      rw [hrhs] at hmul
      have hmul' : U.b * ((j : ℝ) * U.a) < U.b * U.d := by linarith
      exact lt_of_mul_lt_mul_left hmul' (le_of_lt U.hb)
    have hbefore : S0.lastTime + (j : ℝ) * U.a < S0.lastTime + U.d := by linarith
    obtain ⟨extA, hextA, _, hInvAj⟩ :=
      replayIterSlowDrain hInvA0 hLS0 hCut.legalA hS0time j hbefore
    obtain ⟨extB, hextB, _, hInvBj⟩ :=
      replayIterSlowDrain hInvB0 hLS0 hCut.legalB (hS0time.trans hCut.sameTime) j hbefore
    have hmapA := hInvAj.latched_eq w hwF
    have hmapB := hInvBj.latched_eq w hwF
    rw [hj_lat, Option.map_some] at hmapA hmapB
    cases hAopt : ((extA.config P).loc w).latched with
    | none => simp [hAopt] at hmapA
    | some dA =>
      cases hBopt : ((extB.config P).loc w).latched with
      | none => simp [hBopt] at hmapB
      | some dB =>
        simp only [hAopt, Option.map_some, Option.some.injEq] at hmapA
        simp only [hBopt, Option.map_some, Option.some.injEq] at hmapB
        exact ⟨extA, extB, w, dec.value, hwF, hextA, hextB,
          hInvAj.aliveOut_R w hwF, hInvBj.aliveOut_R w hwF,
          ⟨dA, hAopt, hmapA⟩, ⟨dB, hBopt, hmapB⟩⟩

/-! ## Section 5: Uniform-Delivery Ordered-Crash Chain up to `(f - 1) * d` -/

/-- Block-aligned trace at block `r` (`m` fast ticks per block, clean old queues, no crash on
    the final tick, and at most `r` total crashes). -/
structure BlockTrace (P : LocalProgram n S M) (U : UncertaintyParams) (m r : ℕ)
    (tr : Trace n) : Prop where
  legal : LegalTrace P U tr
  tickIdx : tr.lastTickIdx = r * m
  time : tr.lastTime = ((r * m : ℕ) : ℝ) * U.a
  cleanOld : ∀ u q, oldQueue P tr u q = []
  noLastCrash : ∀ i, tr.lastTick.act i = .step
  budget : (crashedSet (tr.config P)).card ≤ r

/-- Shared-observer link between two depth-`r` block traces away from one process `p`. -/
structure BlockLink (P : LocalProgram n S M) (U : UncertaintyParams) (m r : ℕ)
    (A B : Trace n) (p : Fin n) : Prop where
  left : BlockTrace P U m r A
  right : BlockTrace P U m r B
  alive_eq : ∀ q, q ≠ p → (A.config P).alive q = (B.config P).alive q
  loc_eq : ∀ q, q ≠ p → (A.config P).alive q = true → (A.config P).loc q = (B.config P).loc q
  queues_eq : ∀ u, u ≠ p → ∀ q, (A.config P).queues u q = (B.config P).queues u q

/-- Finite chain of `BlockLink` edges at block depth `r`. -/
inductive BlockChain (P : LocalProgram n S M) (U : UncertaintyParams) (m r : ℕ) :
    Trace n → Trace n → Prop where
  | refl {A : Trace n} : BlockTrace P U m r A → BlockChain P U m r A A
  | edge {A B : Trace n} {p : Fin n} : BlockLink P U m r A B p → BlockChain P U m r A B
  | trans {A B C : Trace n} :
      BlockChain P U m r A B → BlockChain P U m r B C → BlockChain P U m r A C

theorem BlockLink.symm {P : LocalProgram n S M} {U : UncertaintyParams} {m r : ℕ}
    {A B : Trace n} {p : Fin n} (h : BlockLink P U m r A B p) :
    BlockLink P U m r B A p where
  left := h.right
  right := h.left
  alive_eq q hq := (h.alive_eq q hq).symm
  loc_eq q hq hb := (h.loc_eq q hq ((h.alive_eq q hq).trans hb)).symm
  queues_eq u hu q := (h.queues_eq u hu q).symm

theorem BlockChain.rightBlock {P : LocalProgram n S M} {U : UncertaintyParams} {m r : ℕ}
    {A B : Trace n} (chain : BlockChain P U m r A B) : BlockTrace P U m r B := by
  induction chain with
  | refl h => exact h
  | edge h => exact h.right
  | trans _ _ _ ih => exact ih

theorem BlockChain.symm {P : LocalProgram n S M} {U : UncertaintyParams} {m r : ℕ}
    {A B : Trace n} (h : BlockChain P U m r A B) : BlockChain P U m r B A := by
  induction h with
  | refl hA => exact .refl hA
  | edge hE => exact .edge hE.symm
  | trans _ _ ih₁ ih₂ => exact .trans ih₂ ih₁

/-- A depth-`(f - 1)` `BlockLink` directly satisfies `CutIndist` with `|F| ≤ f`. -/
theorem BlockLink.toCutIndist {P : LocalProgram n S M} {U : UncertaintyParams} {m f : ℕ}
    (hf1 : 1 ≤ f) {A B : Trace n} {p : Fin n}
    (h : BlockLink P U m (f - 1) A B p) :
    CutIndist P U f A B (insert p (crashedSet (A.config P))) where
  legalA := h.left.legal
  legalB := h.right.legal
  sameIdx := h.left.tickIdx.trans h.right.tickIdx.symm
  sameTime := h.left.time.trans h.right.time.symm
  card_le := by
    have h1 := Finset.card_insert_le p (crashedSet (A.config P))
    have h2 := h.left.budget
    omega
  crashedA_sub i hi := Finset.mem_insert_of_mem (mem_crashedSet.mpr hi)
  crashedB_sub i hi := by
    by_cases hp : i = p
    · subst hp; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (mem_crashedSet.mpr ((h.alive_eq i hp).trans hi))
  loc_eq q hq := by
    have hqp : q ≠ p := fun heq => hq (heq ▸ Finset.mem_insert_self _ _)
    have halive : (A.config P).alive q = true := by
      cases ha : (A.config P).alive q
      · exact False.elim (hq (Finset.mem_insert_of_mem (mem_crashedSet.mpr ha)))
      · rfl
    exact h.loc_eq q hqp halive
  old_eq u q _ := by rw [h.left.cleanOld u q, h.right.cleanOld u q]
  fresh_eq u q hu _ := by
    have hup : u ≠ p := fun heq => hu (heq ▸ Finset.mem_insert_self _ _)
    have hqeq := h.queues_eq u hup q
    rw [config_queues_eq_old_append_fresh, config_queues_eq_old_append_fresh,
      h.left.cleanOld u q, h.right.cleanOld u q, List.nil_append, List.nil_append] at hqeq
    exact hqeq

/-- Replace only the action function on the last tick of `tr`. -/
def replaceLastAct (tr : Trace n) (act : Fin n → ProcAction) : Trace n :=
  tr.replaceLast ⟨tr.lastTime, tr.lastTick.deliv, act⟩

@[simp] theorem replaceLastAct_idx (tr : Trace n) (act : Fin n → ProcAction) :
    (replaceLastAct tr act).lastTickIdx = tr.lastTickIdx := by
  simp [replaceLastAct]

@[simp] theorem replaceLastAct_time (tr : Trace n) (act : Fin n → ProcAction) :
    (replaceLastAct tr act).lastTime = tr.lastTime := by
  simp [replaceLastAct]

theorem replaceLastAct_local {P : LocalProgram n S M} {tr : Trace n}
    {act : Fin n → ProcAction} {i : Fin n} (eq : act i = tr.lastTick.act i) :
    ((replaceLastAct tr act).config P).alive i = (tr.config P).alive i ∧
    ((replaceLastAct tr act).config P).loc i = (tr.config P).loc i ∧
    ∀ q, ((replaceLastAct tr act).config P).queues i q = (tr.config P).queues i q := by
  unfold replaceLastAct
  rw [Trace.config_replaceLast]
  have original := Trace.config_eq_applyTick P tr
  refine ⟨?_, ?_, ?_⟩
  · rw [original]
    simp only [applyTick, eq]
  · rw [original]
    simp only [applyTick, eq, procTickOutput, Trace.lastTick_time]
  · intro q
    rw [original]
    simp only [applyTick, procEmitted, procTickOutput, eq, Trace.lastTick_time]

theorem replaceLastAct_eq_self {tr : Trace n} {act : Fin n → ProcAction}
    (h : ∀ i, tr.lastTick.act i = act i) : replaceLastAct tr act = tr := by
  have htk : (⟨tr.lastTime, tr.lastTick.deliv, act⟩ : TickSpec n) = tr.lastTick := by
    cases tr with
    | first input tk0 =>
      cases tk0
      simp only [Trace.lastTime, Trace.lastTick] at h ⊢
      congr 1
      funext i
      exact (h i).symm
    | snoc prev tk =>
      cases tk
      simp only [Trace.lastTime, Trace.lastTick] at h ⊢
      congr 1
      funext i
      exact (h i).symm
  cases tr with
  | first input tk0 =>
    change Trace.first input {time := tk0.time, deliv := tk0.deliv, act := act} = _
    exact congrArg (Trace.first input) htk
  | snoc prev tk =>
    change Trace.snoc prev {time := tk.time, deliv := tk.deliv, act := act} = _
    exact congrArg (Trace.snoc prev) htk

/-- Append `steps` zero-delivery fast ticks (gap `a`) with per-step action functions `acts`. -/
def runHolds (U : UncertaintyParams) (tr : Trace n) :
    (steps : ℕ) → (ℕ → Fin n → ProcAction) → Trace n
  | 0, _ => tr
  | k + 1, acts =>
    let prev := runHolds U tr k acts
    .snoc prev ⟨prev.lastTime + U.a, fun _ _ => 0, acts k⟩

theorem runHolds_lastTickIdx (U : UncertaintyParams) (tr : Trace n) (steps : ℕ)
    (acts : ℕ → Fin n → ProcAction) :
    (runHolds U tr steps acts).lastTickIdx = tr.lastTickIdx + steps := by
  induction steps with
  | zero => rfl
  | succ k ih =>
    simp only [runHolds, Trace.lastTickIdx, ih]
    omega

theorem runHolds_lastTime (U : UncertaintyParams) (tr : Trace n) (steps : ℕ)
    (acts : ℕ → Fin n → ProcAction) :
    (runHolds U tr steps acts).lastTime = tr.lastTime + (steps : ℝ) * U.a := by
  induction steps with
  | zero => simp [runHolds]
  | succ k ih =>
    change (runHolds U tr k acts).lastTime + U.a = _
    rw [ih]
    push_cast
    ring

theorem runHolds_input (U : UncertaintyParams) (tr : Trace n) (steps : ℕ)
    (acts : ℕ → Fin n → ProcAction) :
    (runHolds U tr steps acts).input = tr.input := by
  induction steps with
  | zero => rfl
  | succ k ih => exact ih

theorem runHolds_congr (U : UncertaintyParams) (tr : Trace n) (steps : ℕ)
    {acts₁ acts₂ : ℕ → Fin n → ProcAction} (h : ∀ j < steps, acts₁ j = acts₂ j) :
    runHolds U tr steps acts₁ = runHolds U tr steps acts₂ := by
  induction steps with
  | zero => rfl
  | succ k ih =>
    simp only [runHolds]
    rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h k (Nat.lt_succ_self k)]

theorem runHolds_add (U : UncertaintyParams) (tr : Trace n) (a b : ℕ)
    (acts : ℕ → Fin n → ProcAction) :
    runHolds U tr (a + b) acts =
      runHolds U (runHolds U tr a acts) b (fun j => acts (a + j)) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Nat.add_succ]
    simp only [runHolds]
    rw [ih]

theorem runHolds_queuesAfter (P : LocalProgram n S M) (U : UncertaintyParams)
    (tr : Trace n) (steps : ℕ) (acts : ℕ → Fin n → ProcAction)
    (hpre : QueuesAfter tr.lastTime (tr.config P)) :
    QueuesAfter tr.lastTime ((runHolds U tr steps acts).config P) := by
  induction steps with
  | zero => exact hpre
  | succ k ih =>
    simp only [runHolds, Trace.config]
    apply applyTick_queuesAfter P _ _ _ ih
    rw [runHolds_lastTime]
    have hnonneg : 0 ≤ (k : ℝ) * U.a := by
      have ha0 : (0 : ℝ) ≤ U.a := le_of_lt U.ha
      positivity
    linarith [U.ha]

theorem runHolds_legal {P : LocalProgram n S M} {U : UncertaintyParams} {m : ℕ}
    (hm_lt : ((m - 1 : ℕ) : ℝ) * U.a < U.d)
    {tr : Trace n} (hL : LegalTrace P U tr) (hafter : QueuesAfter tr.lastTime (tr.config P))
    (steps : ℕ) (hsteps : steps ≤ m - 1)
    (acts : ℕ → Fin n → ProcAction)
    (hcrash : ∀ j < steps, ∀ i prefLen,
      ((runHolds U tr j acts).config P).alive i = true →
      acts j i = .crash prefLen →
      prefLen ≤ (procTickOutput P ((runHolds U tr j acts).config P)
        ⟨(runHolds U tr j acts).lastTime + U.a, fun _ _ => 0, acts j⟩ i).sends.length) :
    LegalTrace P U (runHolds U tr steps acts) := by
  induction steps with
  | zero => exact hL
  | succ k ih =>
    have hk_le : k ≤ m - 1 := by omega
    have hLk := ih hk_le (fun j hj => hcrash j (Nat.lt_succ_of_lt hj))
    refine ⟨hLk, by linarith, by linarith [U.hab], ?_⟩
    refine ⟨fun _ _ => Nat.zero_le _, ?_, ?_, ?_⟩
    · intro u q msg hmsg
      simp [List.take] at hmsg
    · intro u q msg hmsg
      have hge := runHolds_queuesAfter P U tr k acts hafter u q msg hmsg
      rw [runHolds_lastTime]
      have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hsteps
      have hmul : ((k + 1 : ℕ) : ℝ) * U.a ≤ ((m - 1 : ℕ) : ℝ) * U.a :=
        mul_le_mul_of_nonneg_right hk1_le (le_of_lt U.ha)
      have hcast : ((k + 1 : ℕ) : ℝ) * U.a = (k : ℝ) * U.a + U.a := by push_cast; ring
      linarith
    · intro i prefLen halive hact
      exact hcrash k (Nat.lt_succ_self k) i prefLen halive hact

/-- During zero-delivery `runHolds`, a process's state and outgoing queues depend only on its own
    initial state, initial outgoing queues, and own actions. -/
theorem runHolds_proc_agree (P : LocalProgram n S M) (U : UncertaintyParams)
    {base₁ base₂ : Trace n} (hidx : base₁.lastTickIdx = base₂.lastTickIdx)
    (htime : base₁.lastTime = base₂.lastTime)
    (steps : ℕ) {acts₁ acts₂ : ℕ → Fin n → ProcAction}
    {u : Fin n}
    (halive : (base₁.config P).alive u = (base₂.config P).alive u)
    (hloc : (base₁.config P).alive u = true → (base₁.config P).loc u = (base₂.config P).loc u)
    (hacts : ∀ j < steps, acts₁ j u = acts₂ j u) :
    ((runHolds U base₁ steps acts₁).config P).alive u =
      ((runHolds U base₂ steps acts₂).config P).alive u ∧
    (((runHolds U base₁ steps acts₁).config P).alive u = true →
      ((runHolds U base₁ steps acts₁).config P).loc u =
        ((runHolds U base₂ steps acts₂).config P).loc u) ∧
    (∀ w, (base₁.config P).queues u w = (base₂.config P).queues u w →
      ((runHolds U base₁ steps acts₁).config P).queues u w =
        ((runHolds U base₂ steps acts₂).config P).queues u w) := by
  induction steps with
  | zero => exact ⟨halive, hloc, fun _ hq => hq⟩
  | succ k ih =>
    obtain ⟨ihA, ihL, ihQ⟩ := ih (fun j hj => hacts j (Nat.lt_succ_of_lt hj))
    have htkIdx : (runHolds U base₁ k acts₁).lastTickIdx =
        (runHolds U base₂ k acts₂).lastTickIdx := by
      rw [runHolds_lastTickIdx, runHolds_lastTickIdx, hidx]
    have htkTime : (runHolds U base₁ k acts₁).lastTime =
        (runHolds U base₂ k acts₂).lastTime := by
      rw [runHolds_lastTime, runHolds_lastTime, htime]
    have hactk : acts₁ k u = acts₂ k u := hacts k (Nat.lt_succ_self k)
    refine ⟨?_, ?_, ?_⟩
    · simp only [runHolds, Trace.config, applyTick, ihA, hactk]
    · intro ha'
      simp only [runHolds, Trace.config, applyTick] at ha' ⊢
      cases hc1 : ((runHolds U base₁ k acts₁).config P).alive u
      · simp [hc1] at ha'
      · have hc2 : ((runHolds U base₂ k acts₂).config P).alive u = true := ihA.symm.trans hc1
        have hloc_k := ihL hc1
        simp only [hc1, hc2, ite_true, hactk] at ha' ⊢
        cases hact2 : acts₂ k u
        · simp only [procTickOutput, deliveredInbox_zero, hloc_k, htkIdx, htkTime]
        · simp [hact2] at ha'
    · intro w hqw
      have hqk := ihQ w hqw
      simp only [runHolds, Trace.config, applyTick, List.drop, hqk]
      congr 1
      simp only [procEmitted, ihA]
      cases hc2 : ((runHolds U base₂ k acts₂).config P).alive u
      · rfl
      · have hc1 : ((runHolds U base₁ k acts₁).config P).alive u = true := ihA.trans hc2
        have hloc_k := ihL hc1
        simp only [ite_true, procTickOutput, deliveredInbox_zero, hloc_k, hactk, htkTime]

/-- Generic block extension: modify actions at tick `0`, run `m - 1` hold ticks, then run a final
    failure-free drain tick. -/
def blockExtend (P : LocalProgram n S M) (U : UncertaintyParams) (m : ℕ)
    (tr : Trace n) (act0 : Fin n → ProcAction) (holdActs : ℕ → Fin n → ProcAction) :
    Trace n :=
  let base := replaceLastAct tr act0
  let mid := runHolds U base (m - 1) holdActs
  .snoc mid (drainTick (mid.config P) (mid.lastTime + U.a))

theorem blockExtend_input (P : LocalProgram n S M) (U : UncertaintyParams) (m : ℕ)
    (tr : Trace n) (act0 : Fin n → ProcAction) (holdActs : ℕ → Fin n → ProcAction) :
    (blockExtend P U m tr act0 holdActs).input = tr.input := by
  change (runHolds U (replaceLastAct tr act0) (m - 1) holdActs).input = tr.input
  rw [runHolds_input]
  cases tr <;> rfl

/-- Clean failure-free block extension. -/
def blockClean (P : LocalProgram n S M) (U : UncertaintyParams) (m : ℕ) (tr : Trace n) :
    Trace n :=
  blockExtend P U m tr (fun _ => .step) (fun _ _ => .step)

/-- Block extension crashing process `p` at local block tick `s < m` with send prefix `prefLen`. -/
def blockCrashAt (P : LocalProgram n S M) (U : UncertaintyParams) (m : ℕ)
    (tr : Trace n) (p : Fin n) (s prefLen : ℕ) : Trace n :=
  match s with
  | 0 =>
    blockExtend P U m tr
      (fun i => if i = p then .crash prefLen else .step)
      (fun _ _ => .step)
  | k + 1 =>
    blockExtend P U m tr
      (fun _ => .step)
      (fun j i => if j = k ∧ i = p then .crash prefLen else .step)

/-- Nominal outgoing sends of process `p` at local block tick `s` during a clean block from `tr`. -/
def nomSendsAt (P : LocalProgram n S M) (U : UncertaintyParams)
    (tr : Trace n) (p : Fin n) : ℕ → List (OutMsg n M)
  | 0 => (procTickOutput P (tr.preConfig P) tr.lastTick p).sends
  | k + 1 =>
    let mid := runHolds U tr k (fun _ _ => .step)
    (procTickOutput P (mid.config P) ⟨mid.lastTime + U.a, fun _ _ => 0, fun _ => .step⟩ p).sends

theorem blockExtend_cleanOld (P : LocalProgram n S M) (U : UncertaintyParams) (m : ℕ)
    (tr : Trace n) (act0 : Fin n → ProcAction) (holdActs : ℕ → Fin n → ProcAction)
    (u q : Fin n) :
    oldQueue P (blockExtend P U m tr act0 holdActs) u q = [] := by
  simp only [blockExtend, oldQueue, Trace.preConfig_snoc, Trace.lastTick, drainTick]
  exact drop_self_length _

theorem blockExtend_blockTrace {P : LocalProgram n S M} {U : UncertaintyParams} {m r : ℕ}
    (hm1 : 1 ≤ m) (hm_lt : ((m - 1 : ℕ) : ℝ) * U.a < U.d)
    {tr : Trace n} (hBT : BlockTrace P U m r tr)
    (act0 : Fin n → ProcAction) (holdActs : ℕ → Fin n → ProcAction)
    (hcrash0 : ∀ i prefLen, (tr.preConfig P).alive i = true → act0 i = .crash prefLen →
      prefLen ≤ (procTickOutput P (tr.preConfig P) tr.lastTick i).sends.length)
    (hcrashH : ∀ j < m - 1, ∀ i prefLen,
      ((runHolds U (replaceLastAct tr act0) j holdActs).config P).alive i = true →
      holdActs j i = .crash prefLen →
      prefLen ≤ (procTickOutput P
        ((runHolds U (replaceLastAct tr act0) j holdActs).config P)
        ⟨(runHolds U (replaceLastAct tr act0) j holdActs).lastTime + U.a,
          fun _ _ => 0, holdActs j⟩ i).sends.length)
    (hbudget : (crashedSet ((blockExtend P U m tr act0 holdActs).config P)).card ≤ r + 1) :
    BlockTrace P U m (r + 1) (blockExtend P U m tr act0 holdActs) := by
  let base := replaceLastAct tr act0
  have hLbase : LegalTrace P U base := by
    apply legalTrace_replaceLast hBT.legal rfl
    have hb := hBT.legal.lastTickBody
    refine ⟨hb.deliv_le, ?_, ?_, ?_⟩
    · simpa only [Trace.lastTick_time] using hb.recv_strict
    · simpa only [Trace.lastTick_time] using hb.delay_bound
    intro i prefLen halive hact
    exact hcrash0 i prefLen halive hact
  have hafter : QueuesAfter base.lastTime (base.config P) := by
    intro u q msg hmsg
    rw [config_queues_eq_old_append_fresh] at hmsg
    have hold0 : oldQueue P base u q = [] := by
      have old := hBT.cleanOld u q
      cases tr <;> exact old
    rw [hold0, List.nil_append] at hmsg
    rw [freshQueue_sendTime_eq P base u q hmsg]
  have hLmid : LegalTrace P U (runHolds U base (m - 1) holdActs) :=
    runHolds_legal hm_lt hLbase hafter (m - 1) (le_refl _) holdActs hcrashH
  refine ⟨?_, ?_, ?_, blockExtend_cleanOld P U m tr act0 holdActs, fun _ => rfl, hbudget⟩
  · refine ⟨hLmid, ?_, ?_, ?_⟩
    · exact le_rfl
    · change _ + U.a ≤ _ + U.b
      linarith [U.hab]
    · exact legalTickBody_drainTick P U _ (legalTrace_queuesBefore hLmid) (by linarith [U.ha])
  · simp only [blockExtend, Trace.lastTickIdx, runHolds_lastTickIdx, replaceLastAct,
      Trace.lastTickIdx_replaceLast, hBT.tickIdx]
    have hmul : (r + 1) * m = r * m + m := Nat.succ_mul r m
    omega
  · change (runHolds U base (m - 1) holdActs).lastTime + U.a = _
    rw [runHolds_lastTime]
    have baseTime : base.lastTime = tr.lastTime := by
      exact Trace.lastTime_replaceLast tr _
    rw [baseTime, hBT.time]
    have hsub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub hm1, Nat.cast_one]
    rw [hsub]
    push_cast
    ring

theorem blockClean_alive {P : LocalProgram n S M} {U : UncertaintyParams} {m r : ℕ}
    {tr : Trace n} (hBT : BlockTrace P U m r tr) :
    ((blockClean P U m tr).config P).alive = (tr.config P).alive := by
  have hbase : replaceLastAct tr (fun _ => .step) = tr := replaceLastAct_eq_self hBT.noLastCrash
  unfold blockClean blockExtend
  rw [hbase]
  simp only [Trace.config]
  rw [applyTick_alive_eq_of_step _ _ _ _ (fun _ => rfl)]
  have hholds : ∀ k, ((runHolds U tr k (fun _ _ => .step)).config P).alive = (tr.config P).alive := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [runHolds, Trace.config]
      rw [applyTick_alive_eq_of_step _ _ _ _ (fun _ => rfl), ih]
  exact hholds (m - 1)

theorem blockClean_blockTrace {P : LocalProgram n S M} {U : UncertaintyParams} {m r : ℕ}
    (hm1 : 1 ≤ m) (hm_lt : ((m - 1 : ℕ) : ℝ) * U.a < U.d)
    {tr : Trace n} (hBT : BlockTrace P U m r tr) :
    BlockTrace P U m (r + 1) (blockClean P U m tr) := by
  apply blockExtend_blockTrace hm1 hm_lt hBT
  · intro _ _ _ h; cases h
  · intro _ _ _ _ _ h; cases h
  · have hcs : crashedSet ((blockClean P U m tr).config P) = crashedSet (tr.config P) := by
      ext i; simp [mem_crashedSet, blockClean_alive hBT]
    change (crashedSet ((blockClean P U m tr).config P)).card ≤ r + 1
    rw [hcs]
    exact Nat.le_succ_of_le hBT.budget

theorem blockCrashAt_crashed_sub {P : LocalProgram n S M} {U : UncertaintyParams} {m r : ℕ}
    {tr : Trace n} (hBT : BlockTrace P U m r tr) (p : Fin n) (s prefLen : ℕ) :
    crashedSet ((blockCrashAt P U m tr p s prefLen).config P) ⊆
      insert p (crashedSet (tr.config P)) := by
  intro i hi
  rw [mem_crashedSet] at hi
  by_cases hp : i = p
  · subst hp; exact Finset.mem_insert_self _ _
  · apply Finset.mem_insert_of_mem
    rw [mem_crashedSet]
    -- `i ≠ p` takes `.step` at every tick of `blockCrashAt`, preserving its `alive` status from `tr`
    have hpres : ∀ (act0 : Fin n → ProcAction) (holdActs : ℕ → Fin n → ProcAction),
        act0 i = .step → (∀ j, holdActs j i = .step) →
        ((blockExtend P U m tr act0 holdActs).config P).alive i = (tr.config P).alive i := by
      intro act0 holdActs ha0 haH
      have hbase_i : ((replaceLastAct tr act0).config P).alive i = (tr.config P).alive i := by
        rw [replaceLastAct, Trace.config_replaceLast, Trace.config_eq_applyTick]
        simp [applyTick, ha0, hBT.noLastCrash i]
      have hholds_i : ∀ k, ((runHolds U (replaceLastAct tr act0) k holdActs).config P).alive i =
          ((replaceLastAct tr act0).config P).alive i := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
          simp only [runHolds, Trace.config, applyTick, haH k]
          cases ha : ((runHolds U (replaceLastAct tr act0) k holdActs).config P).alive i <;>
            simp [ha] at ih ⊢ <;> exact ih
      simp only [blockExtend, Trace.config]
      rw [applyTick_alive_eq_of_step _ _ _ _ (fun _ => rfl), hholds_i (m - 1), hbase_i]
    cases s with
    | zero =>
      rw [blockCrashAt, hpres _ _ (by simp [hp]) (fun _ => rfl)] at hi
      exact hi
    | succ k =>
      rw [blockCrashAt, hpres _ _ rfl (fun j => by simp [hp])] at hi
      exact hi

theorem blockCrashAt_blockTrace {P : LocalProgram n S M} {U : UncertaintyParams} {m r : ℕ}
    (hm1 : 1 ≤ m) (hm_lt : ((m - 1 : ℕ) : ℝ) * U.a < U.d)
    {tr : Trace n} (hBT : BlockTrace P U m r tr) (p : Fin n) (s prefLen : ℕ)
    (hs : s < m) (hpref : prefLen ≤ (nomSendsAt P U tr p s).length) :
    BlockTrace P U m (r + 1) (blockCrashAt P U m tr p s prefLen) := by
  have hbud : (crashedSet ((blockCrashAt P U m tr p s prefLen).config P)).card ≤ r + 1 := by
    have hle := Finset.card_le_card (blockCrashAt_crashed_sub hBT p s prefLen)
    have hins := Finset.card_insert_le p (crashedSet (tr.config P))
    have hb := hBT.budget
    omega
  cases s with
  | zero =>
    apply blockExtend_blockTrace hm1 hm_lt hBT _ _ _ _ hbud
    · intro i pl _ hact
      by_cases hi : i = p
      · subst hi
        simp only [ite_true, ProcAction.crash.injEq] at hact
        subst hact
        exact hpref
      · simp [hi] at hact
    · intro _ _ _ _ _ h; cases h
  | succ k =>
    have hbase : replaceLastAct tr (fun _ => .step) = tr := replaceLastAct_eq_self hBT.noLastCrash
    apply blockExtend_blockTrace hm1 hm_lt hBT _ _ _ _ hbud
    · intro _ _ _ h; cases h
    · intro j _ i pl _ hact
      by_cases hjk : j = k ∧ i = p
      · rcases hjk with ⟨rfl, rfl⟩
        simp only [and_self, ite_true, ProcAction.crash.injEq] at hact
        subst pl
        have hmid_eq : runHolds U (replaceLastAct tr (fun _ => .step)) j
            (fun j' i' => if j' = j ∧ i' = i then .crash prefLen else .step) =
            runHolds U tr j (fun _ _ => .step) := by
          rw [hbase]
          apply runHolds_congr
          intro j' hj'
          funext i'
          have hne : j' ≠ j := ne_of_lt hj'
          simp [hne]
        rw [hmid_eq]
        exact hpref
      · simp [hjk] at hact

/-- Final drain-tick congruence: if two pre-drain traces agree on every `q ≠ e` in `alive`,
    `loc` (when alive), and all incoming queues into `q`, then after one failure-free drain tick
    they form a `BlockLink` with exception `e`. -/
@[simp] theorem drainTick_act (c : Config n S M) (t : ℝ) (i : Fin n) :
    (drainTick c t).act i = .step := rfl

@[simp] theorem drainTick_deliv (c : Config n S M) (t : ℝ) (u q : Fin n) :
    (drainTick c t).deliv u q = (c.queues u q).length := rfl

@[simp] theorem drainTick_time (c : Config n S M) (t : ℝ) :
    (drainTick c t).time = t := rfl

theorem drainTick_blockLink {P : LocalProgram n S M} {U : UncertaintyParams} {m r : ℕ}
    {mid₁ mid₂ : Trace n} {e : Fin n}
    (hBT₁ : BlockTrace P U m r (.snoc mid₁ (drainTick (mid₁.config P) (mid₁.lastTime + U.a))))
    (hBT₂ : BlockTrace P U m r (.snoc mid₂ (drainTick (mid₂.config P) (mid₂.lastTime + U.a))))
    (hidx : mid₁.lastTickIdx = mid₂.lastTickIdx)
    (htime : mid₁.lastTime = mid₂.lastTime)
    (halive : ∀ q, q ≠ e → (mid₁.config P).alive q = (mid₂.config P).alive q)
    (hloc : ∀ q, q ≠ e → (mid₁.config P).alive q = true →
      (mid₁.config P).loc q = (mid₂.config P).loc q)
    (hinQ : ∀ u q, q ≠ e → (mid₁.config P).queues u q = (mid₂.config P).queues u q) :
    BlockLink P U m r
      (.snoc mid₁ (drainTick (mid₁.config P) (mid₁.lastTime + U.a)))
      (.snoc mid₂ (drainTick (mid₂.config P) (mid₂.lastTime + U.a))) e := by
  have hinbox : ∀ q, q ≠ e →
      deliveredInbox (mid₁.config P) (drainTick (mid₁.config P) (mid₁.lastTime + U.a)).deliv q =
      deliveredInbox (mid₂.config P) (drainTick (mid₂.config P) (mid₂.lastTime + U.a)).deliv q := by
    intro q hq
    unfold deliveredInbox
    apply concatMap_congr
    intro u _
    simp only [drainTick, hinQ u q hq]
  refine ⟨hBT₁, hBT₂, ?_, ?_, ?_⟩
  · intro q hq
    simp only [Trace.config]
    rw [applyTick_alive_eq_of_step _ _ _ _ (fun _ => rfl),
      applyTick_alive_eq_of_step _ _ _ _ (fun _ => rfl)]
    exact halive q hq
  · intro q hq ha1
    simp only [Trace.config] at ha1 ⊢
    rw [applyTick_alive_eq_of_step _ _ _ _ (fun _ => rfl)] at ha1
    have ha2 : (mid₂.config P).alive q = true := (halive q hq).symm.trans ha1
    have inbox := hinbox q hq
    rw [htime] at inbox
    simp only [applyTick, drainTick_act, drainTick_time, ha1, ha2, ite_true, procTickOutput,
      hloc q hq ha1, hidx, htime, inbox]
  · intro u hu q
    simp only [Trace.config, applyTick, drainTick_act, drainTick_deliv, drainTick_time, drop_self_length, List.nil_append,
      procEmitted, halive u hu, htime]
    cases ha2 : (mid₂.config P).alive u
    · rfl
    · have ha1 : (mid₁.config P).alive u = true := (halive u hu).trans ha2
      have inbox := hinbox u hu
      rw [htime] at inbox
      simp only [ite_true, procTickOutput, hloc u hu ha1, inbox]

private theorem fullStopCompare (P : LocalProgram n S M)
    (cfg : Config n S M) (k : ℕ) (time : ℝ) (deliv : Fin n → Fin n → ℕ) (p : Fin n) :
    let clean : TickSpec n := ⟨time, deliv, fun _ => .step⟩
    let stop : TickSpec n := ⟨time, deliv, fun i =>
      if i = p then .crash (procTickOutput P cfg clean p).sends.length else .step⟩
    let a := applyTick P k cfg clean
    let b := applyTick P k cfg stop
    (∀ i, i ≠ p → a.alive i = b.alive i ∧ a.loc i = b.loc i) ∧
    (∀ u q, a.queues u q = b.queues u q) ∧ b.alive p = false := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro i distinct
    simp [applyTick, procTickOutput, distinct]
  · intro u q
    by_cases eq : u = p
    · subst p
      cases live : cfg.alive u <;> simp [applyTick, procEmitted, procTickOutput, live]
    · simp [applyTick, procEmitted, procTickOutput, eq]
  · cases live : cfg.alive p <;> simp [applyTick, live]

private theorem afterEmptyStop (P : LocalProgram n S M) (a b : Config n S M)
    (k : ℕ) (time : ℝ) (p : Fin n)
    (other : ∀ i, i ≠ p → a.alive i = b.alive i ∧ a.loc i = b.loc i)
    (sameQueues : ∀ u q, a.queues u q = b.queues u q) (dead : b.alive p = false) :
    let left := applyTick P k a
      ⟨time, fun _ _ => 0, fun i => if i = p then .crash 0 else .step⟩
    let right := applyTick P k b ⟨time, fun _ _ => 0, fun _ => .step⟩
    ∀ i, left.alive i = right.alive i ∧
      (left.alive i = true → left.loc i = right.loc i) ∧
      ∀ q, left.queues i q = right.queues i q := by
  dsimp only
  intro i
  by_cases eq : i = p
  · subst i
    cases live : a.alive p <;> simp [applyTick, dead, live, procEmitted, sameQueues]
  · obtain ⟨life, loc⟩ := other i eq
    simp [applyTick, eq, life, loc, procTickOutput, procEmitted, deliveredInbox_zero, sameQueues]

/-- Transition 1 of the silencing chain: `blockClean` to `blockCrashAt (m - 1) fullLength`. -/
theorem blockClean_to_lastCrash {P : LocalProgram n S M} {U : UncertaintyParams} {m r : ℕ}
    (hm1 : 1 ≤ m) (hm_lt : ((m - 1 : ℕ) : ℝ) * U.a < U.d)
    {tr : Trace n} (hBT : BlockTrace P U m r tr) (p : Fin n) :
    BlockLink P U m (r + 1)
      (blockClean P U m tr)
      (blockCrashAt P U m tr p (m - 1) (nomSendsAt P U tr p (m - 1)).length) p := by
  have hBT1 := blockClean_blockTrace hm1 hm_lt hBT
  have hBT2 := blockCrashAt_blockTrace hm1 hm_lt hBT p (m - 1)
    (nomSendsAt P U tr p (m - 1)).length (by omega) (le_refl _)
  have hbase : replaceLastAct tr (fun _ => .step) = tr := replaceLastAct_eq_self hBT.noLastCrash
  cases hm_eq : m with
  | zero => omega
  | succ m' =>
    cases m' with
    | zero =>
      subst hm_eq
      apply drainTick_blockLink hBT1 hBT2
        (by simp [runHolds]) (by simp [runHolds])
      · intro q hq
        simp [runHolds, replaceLastAct, Trace.config_replaceLast, applyTick, hq]
      · intro q hq _
        simp [runHolds, replaceLastAct, Trace.config_replaceLast, applyTick,
          procTickOutput, hq]
      · intro u q _
        simp only [Nat.zero_add, Nat.sub_self, runHolds, replaceLastAct, Trace.config_replaceLast,
          applyTick, procEmitted]
        by_cases eq : u = p
        · subst p
          cases alive : (tr.preConfig P).alive u <;>
            simp [nomSendsAt, procTickOutput]
        · simp [eq, procTickOutput]
    | succ k =>
      -- `m = k + 2`: `m - 1 = k + 1`, crash happens on the final hold tick `k`
      subst hm_eq
      have hmid_prev :
          runHolds U tr k
            (fun j i => if j = k ∧ i = p then
              .crash (nomSendsAt P U tr p (k + 1)).length else .step) =
          runHolds U tr k (fun _ _ => .step) := by
        apply runHolds_congr
        intro j hj
        funext i
        have hne : j ≠ k := ne_of_lt hj
        simp [hne]
      apply drainTick_blockLink hBT1 hBT2
      · simp [runHolds_lastTickIdx, replaceLastAct]
      · simp [runHolds_lastTime, replaceLastAct]
      · intro q hq
        simp only [Nat.add_sub_cancel, runHolds,
          hbase, hmid_prev, Trace.config, applyTick, hq, and_false, ite_false]

      · intro q hq _
        simp only [Nat.add_sub_cancel, runHolds,
          hbase, hmid_prev, Trace.config, applyTick, hq, and_false, ite_false]
        try simp [procTickOutput]
      · intro u q _
        simp only [Nat.add_sub_cancel, runHolds,
          hbase, hmid_prev, Trace.config, applyTick]
        simp only [procEmitted]
        congr 1
        by_cases hup : u = p
        · subst hup
          cases halive : ((runHolds U tr k (fun _ _ => .step)).config P).alive u
          · simp
          · simp only [ite_true, and_self, nomSendsAt]
            simp [procTickOutput]
        · simp [hup, procTickOutput]

/-- Transition 2 of the silencing chain: dropping one outgoing message from `p`'s crash prefix
    at local tick `s` changes only the destination `x.dst` of that message. -/
theorem crash_step_prefLen {P : LocalProgram n S M} {U : UncertaintyParams} {m r : ℕ}
    (hm1 : 1 ≤ m) (hm_lt : ((m - 1 : ℕ) : ℝ) * U.a < U.d)
    {tr : Trace n} (hBT : BlockTrace P U m r tr) (p : Fin n) (s j : ℕ)
    (hs : s < m) (hj : j < (nomSendsAt P U tr p s).length) :
    ∃ e : Fin n,
      BlockLink P U m (r + 1)
        (blockCrashAt P U m tr p s (j + 1))
        (blockCrashAt P U m tr p s j) e := by
  obtain ⟨x, hx⟩ := take_succ_eq_append (nomSendsAt P U tr p s) j hj
  refine ⟨x.dst, ?_⟩
  have hBT1 := blockCrashAt_blockTrace hm1 hm_lt hBT p s (j + 1) hs hj
  have hBT2 := blockCrashAt_blockTrace hm1 hm_lt hBT p s j hs (Nat.le_of_lt hj)
  have hfilter_ne : ∀ w : Fin n, w ≠ x.dst →
      ((nomSendsAt P U tr p s).take (j + 1)).filter (fun msg => decide (msg.dst = w)) =
      ((nomSendsAt P U tr p s).take j).filter (fun msg => decide (msg.dst = w)) := by
    intro w hw
    rw [hx, filter_append_aux]
    have hne : decide (x.dst = w) = false := decide_eq_false (Ne.symm hw)
    simp [List.filter, hne]
  cases s with
  | zero =>
    let b1 := replaceLastAct tr (fun i => if i = p then .crash (j + 1) else .step)
    let b2 := replaceLastAct tr (fun i => if i = p then .crash j else .step)
    have hagree : ∀ u : Fin n,
        (b1.config P).alive u = (b2.config P).alive u ∧
        ((b1.config P).alive u = true → (b1.config P).loc u = (b2.config P).loc u) ∧
        (∀ w, w ≠ x.dst → (b1.config P).queues u w = (b2.config P).queues u w) := by
      intro u
      refine ⟨?_, ?_, ?_⟩
      · simp only [b1, b2, replaceLastAct, Trace.config_replaceLast, applyTick]
        by_cases hu : u = p
        · subst hu; cases (tr.preConfig P).alive u <;> simp
        · simp [hu]
      · intro ha1
        simp only [b1, b2, replaceLastAct, Trace.config_replaceLast, applyTick] at ha1 ⊢
        by_cases hu : u = p
        · subst hu; cases hc : (tr.preConfig P).alive u <;> simp [hc] at ha1
        · simp [hu, procTickOutput]
      · intro w hw
        simp only [b1, b2, replaceLastAct, Trace.config_replaceLast, applyTick]
        congr 1
        simp only [procEmitted]
        by_cases hu : u = p
        · subst hu
          cases hc : (tr.preConfig P).alive u
          · simp
          · simp only [ite_true]
            have h1 : (procTickOutput P (tr.preConfig P)
                ⟨tr.lastTime, tr.lastTick.deliv,
                  fun i => if i = u then .crash (j + 1) else .step⟩ u).sends =
                nomSendsAt P U tr u 0 := rfl
            have h2 : (procTickOutput P (tr.preConfig P)
                ⟨tr.lastTime, tr.lastTick.deliv,
                  fun i => if i = u then .crash j else .step⟩ u).sends =
                nomSendsAt P U tr u 0 := rfl
            rw [h1, h2, hfilter_ne w hw]
        · simp [hu, procTickOutput]
    have hIdx : b1.lastTickIdx = b2.lastTickIdx := by simp [b1, b2]
    have hTime : b1.lastTime = b2.lastTime := by simp [b1, b2]
    apply drainTick_blockLink hBT1 hBT2
    · simp [runHolds_lastTickIdx, replaceLastAct]
    · simp [runHolds_lastTime, replaceLastAct]
    · intro q _
      exact (runHolds_proc_agree P U (base₁ := b1) (base₂ := b2) hIdx hTime (m - 1) (hagree q).1 (hagree q).2.1
        (fun _ _ => rfl)).1
    · intro q _ ha
      exact (runHolds_proc_agree P U (base₁ := b1) (base₂ := b2) hIdx hTime (m - 1) (hagree q).1 (hagree q).2.1
        (fun _ _ => rfl)).2.1 ha
    · intro u q hq
      exact (runHolds_proc_agree P U (base₁ := b1) (base₂ := b2) hIdx hTime (m - 1) (hagree u).1 (hagree u).2.1
        (fun _ _ => rfl)).2.2 q ((hagree u).2.2 q hq)
  | succ k =>
    have hbase : replaceLastAct tr (fun _ => .step) = tr := replaceLastAct_eq_self hBT.noLastCrash
    let acts1 : ℕ → Fin n → ProcAction :=
      fun idx i => if idx = k ∧ i = p then .crash (j + 1) else .step
    let acts2 : ℕ → Fin n → ProcAction :=
      fun idx i => if idx = k ∧ i = p then .crash j else .step
    have hsplit : m - 1 = (k + 1) + ((m - 1) - (k + 1)) := by omega
    have hprev1 : runHolds U tr k acts1 = runHolds U tr k (fun _ _ => .step) :=
      runHolds_congr U tr k (fun idx hidx => by
        funext i; have hne : idx ≠ k := ne_of_lt hidx; simp [acts1, hne])
    have hprev2 : runHolds U tr k acts2 = runHolds U tr k (fun _ _ => .step) :=
      runHolds_congr U tr k (fun idx hidx => by
        funext i; have hne : idx ≠ k := ne_of_lt hidx; simp [acts2, hne])
    let c1 := runHolds U tr (k + 1) acts1
    let c2 := runHolds U tr (k + 1) acts2
    have hagree : ∀ u : Fin n,
        (c1.config P).alive u = (c2.config P).alive u ∧
        ((c1.config P).alive u = true → (c1.config P).loc u = (c2.config P).loc u) ∧
        (∀ w, w ≠ x.dst → (c1.config P).queues u w = (c2.config P).queues u w) := by
      intro u
      refine ⟨?_, ?_, ?_⟩
      · simp only [c1, c2, runHolds, hprev1, hprev2, Trace.config, applyTick, acts1, acts2]
        by_cases hu : u = p
        · subst hu
          cases ((runHolds U tr k (fun _ _ => .step)).config P).alive u <;> simp
        · simp [hu]
      · intro ha1
        simp only [c1, c2, runHolds, hprev1, hprev2, Trace.config, applyTick, acts1, acts2] at ha1 ⊢
        by_cases hu : u = p
        · subst hu
          cases hc : ((runHolds U tr k (fun _ _ => .step)).config P).alive u <;> simp [hc] at ha1
        · simp [hu, procTickOutput]
      · intro w hw
        simp only [c1, c2, runHolds, hprev1, hprev2, Trace.config, applyTick, acts1, acts2]
        congr 1
        simp only [procEmitted]
        by_cases hu : u = p
        · subst hu
          cases hc : ((runHolds U tr k (fun _ _ => .step)).config P).alive u
          · simp
          · simp only [ite_true, and_self]
            have eq := hfilter_ne w hw
            simp only [nomSendsAt, procTickOutput] at eq
            simp only [procTickOutput]
            rw [eq]
        · simp [hu, procTickOutput]
    have hc_idx : c1.lastTickIdx = c2.lastTickIdx := by
      simp [c1, c2, runHolds_lastTickIdx]
    have hc_time : c1.lastTime = c2.lastTime := by
      simp [c1, c2, runHolds_lastTime]
    have htail_eq : ∀ u : Fin n,
        ((runHolds U (replaceLastAct tr (fun _ => .step)) (m - 1) acts1).config P).alive u =
          ((runHolds U (replaceLastAct tr (fun _ => .step)) (m - 1) acts2).config P).alive u ∧
        (((runHolds U (replaceLastAct tr (fun _ => .step)) (m - 1) acts1).config P).alive u = true →
          ((runHolds U (replaceLastAct tr (fun _ => .step)) (m - 1) acts1).config P).loc u =
            ((runHolds U (replaceLastAct tr (fun _ => .step)) (m - 1) acts2).config P).loc u) ∧
        (∀ w, w ≠ x.dst →
          ((runHolds U (replaceLastAct tr (fun _ => .step)) (m - 1) acts1).config P).queues u w =
            ((runHolds U (replaceLastAct tr (fun _ => .step)) (m - 1) acts2).config P).queues u w) := by
      intro u
      rw [hbase, hsplit,
        runHolds_add U tr (k + 1) ((m - 1) - (k + 1)) acts1,
        runHolds_add U tr (k + 1) ((m - 1) - (k + 1)) acts2]
      have hres := runHolds_proc_agree P U hc_idx hc_time ((m - 1) - (k + 1))
        (hagree u).1 (hagree u).2.1
        (fun idx _ => by
          have hne : k + 1 + idx ≠ k := by omega
          change acts1 (k + 1 + idx) u = acts2 (k + 1 + idx) u
          simp [acts1, acts2, hne])
      exact ⟨hres.1, hres.2.1, fun w hw => hres.2.2 w ((hagree u).2.2 w hw)⟩
    apply drainTick_blockLink hBT1 hBT2
    · simp [runHolds_lastTickIdx, replaceLastAct]
    · simp [runHolds_lastTime, replaceLastAct]
    · intro q _; exact (htail_eq q).1
    · intro q _ ha; exact (htail_eq q).2.1 ha
    · intro u q hq; exact (htail_eq u).2.2 q hq

/-- Transition 3 of the silencing chain: crashing `p` with empty sends at local tick `s + 1`
    produces the exact same delivered state as crashing `p` with full sends at local tick `s`. -/
theorem crash_step_tick {P : LocalProgram n S M} {U : UncertaintyParams} {m r : ℕ}
    (hm1 : 1 ≤ m) (hm_lt : ((m - 1 : ℕ) : ℝ) * U.a < U.d)
    {tr : Trace n} (hBT : BlockTrace P U m r tr) (p : Fin n) (s : ℕ)
    (hs : s + 1 < m) :
    BlockLink P U m (r + 1)
      (blockCrashAt P U m tr p (s + 1) 0)
      (blockCrashAt P U m tr p s (nomSendsAt P U tr p s).length) p := by
  have hBT1 := blockCrashAt_blockTrace hm1 hm_lt hBT p (s + 1) 0 hs (Nat.zero_le _)
  have hBT2 := blockCrashAt_blockTrace hm1 hm_lt hBT p s (nomSendsAt P U tr p s).length
    (by omega) (le_refl _)
  have hbase : replaceLastAct tr (fun _ => .step) = tr := replaceLastAct_eq_self hBT.noLastCrash
  cases s with
  | zero =>
    have hsplit : m - 1 = 1 + ((m - 1) - 1) := by omega
    let acts1 : ℕ → Fin n → ProcAction := fun idx i => if idx = 0 ∧ i = p then .crash 0 else .step
    let acts2 : ℕ → Fin n → ProcAction := fun _ _ => .step
    let b2 := replaceLastAct tr (fun i => if i = p then .crash (nomSendsAt P U tr p 0).length else .step)
    let c1 := runHolds U tr 1 acts1
    let c2 := runHolds U b2 1 acts2
    have baseView : (∀ i, i ≠ p → (tr.config P).alive i = (b2.config P).alive i ∧
          (tr.config P).loc i = (b2.config P).loc i) ∧
        (∀ u q, (tr.config P).queues u q = (b2.config P).queues u q) ∧
        (b2.config P).alive p = false := by
      have view := fullStopCompare P (tr.preConfig P) tr.lastTickIdx tr.lastTime tr.lastTick.deliv p
      have cleanEq : tr.config P =
          applyTick P tr.lastTickIdx (tr.preConfig P) ⟨tr.lastTime, tr.lastTick.deliv, fun _ => .step⟩ := by
        conv_lhs => rw [← hbase]
        exact Trace.config_replaceLast P tr _
      have stopEq := Trace.config_replaceLast P tr
        ⟨tr.lastTime, tr.lastTick.deliv, fun i => if i = p then
          .crash (nomSendsAt P U tr p 0).length else .step⟩
      have b2eq : b2.config P = _ := stopEq
      rw [cleanEq, b2eq]
      exact view
    have hagree : ∀ u : Fin n,
        (c1.config P).alive u = (c2.config P).alive u ∧
        ((c1.config P).alive u = true → (c1.config P).loc u = (c2.config P).loc u) ∧
        (∀ w, (c1.config P).queues u w = (c2.config P).queues u w) := by
      have sameTime : b2.lastTime = tr.lastTime := by simp [b2]
      have sameIndex : b2.lastTickIdx = tr.lastTickIdx := by simp [b2]
      simpa only [c1, c2, Trace.config, runHolds, acts1, acts2, true_and, sameTime, sameIndex]
        using afterEmptyStop P (tr.config P) (b2.config P) (tr.lastTickIdx + 1)
          (tr.lastTime + U.a) p baseView.1 baseView.2.1 baseView.2.2
    have hc_idx : c1.lastTickIdx = c2.lastTickIdx := by
      simp [c1, c2, b2, runHolds_lastTickIdx, replaceLastAct]
    have hc_time : c1.lastTime = c2.lastTime := by
      simp [c1, c2, b2, runHolds_lastTime, replaceLastAct]
    have htail_eq : ∀ u : Fin n,
        ((runHolds U (replaceLastAct tr (fun _ => .step)) (m - 1) acts1).config P).alive u =
          ((runHolds U b2 (m - 1) acts2).config P).alive u ∧
        (((runHolds U (replaceLastAct tr (fun _ => .step)) (m - 1) acts1).config P).alive u = true →
          ((runHolds U (replaceLastAct tr (fun _ => .step)) (m - 1) acts1).config P).loc u =
            ((runHolds U b2 (m - 1) acts2).config P).loc u) ∧
        (∀ w, ((runHolds U (replaceLastAct tr (fun _ => .step)) (m - 1) acts1).config P).queues u w =
          ((runHolds U b2 (m - 1) acts2).config P).queues u w) := by
      intro u
      rw [hbase, hsplit, runHolds_add U tr 1 ((m - 1) - 1) acts1,
        runHolds_add U b2 1 ((m - 1) - 1) acts2]
      have hres := runHolds_proc_agree P U hc_idx hc_time ((m - 1) - 1)
        (acts₁ := fun idx => acts1 (1 + idx)) (acts₂ := fun idx => acts2 (1 + idx))
        (hagree u).1 (hagree u).2.1
        (fun idx _ => by simp [acts1, acts2])
      exact ⟨hres.1, hres.2.1, fun w => hres.2.2 w ((hagree u).2.2 w)⟩
    apply drainTick_blockLink hBT1 hBT2
    · simp [runHolds_lastTickIdx, replaceLastAct]
    · simp [runHolds_lastTime, replaceLastAct]
    · intro q _; exact (htail_eq q).1
    · intro q _ ha; exact (htail_eq q).2.1 ha
    · intro u q _; exact (htail_eq u).2.2 q
  | succ k =>
    have hsplit : m - 1 = (k + 2) + ((m - 1) - (k + 2)) := by omega
    let acts1 : ℕ → Fin n → ProcAction :=
      fun idx i => if idx = k + 1 ∧ i = p then .crash 0 else .step
    let acts2 : ℕ → Fin n → ProcAction :=
      fun idx i => if idx = k ∧ i = p then .crash (nomSendsAt P U tr p (k + 1)).length else .step
    have hprev1 : runHolds U tr k acts1 = runHolds U tr k (fun _ _ => .step) :=
      runHolds_congr U tr k (fun idx hidx => by
        funext i
        have hne : idx ≠ k + 1 := by omega
        simp [acts1, hne])
    have hprev2 : runHolds U tr k acts2 = runHolds U tr k (fun _ _ => .step) :=
      runHolds_congr U tr k (fun idx hidx => by
        funext i
        have hne : idx ≠ k := by omega
        simp [acts2, hne])
    let preK := runHolds U tr k (fun _ _ => .step)
    let m1 := runHolds U tr (k + 1) acts1
    let m2 := runHolds U tr (k + 1) acts2
    have eq1 : m1 = .snoc preK ⟨preK.lastTime + U.a, fun _ _ => 0, fun _ => .step⟩ := by
      have unequal : k ≠ k + 1 := by omega
      simp [m1, runHolds, hprev1, preK, acts1]
    have eq2 : m2 = .snoc preK ⟨preK.lastTime + U.a, fun _ _ => 0, fun i =>
        if i = p then .crash (nomSendsAt P U tr p (k + 1)).length else .step⟩ := by
      simp [m2, runHolds, hprev2, preK, acts2]
    have midView : (∀ i, i ≠ p → (m1.config P).alive i = (m2.config P).alive i ∧
          (m1.config P).loc i = (m2.config P).loc i) ∧
        (∀ u q, (m1.config P).queues u q = (m2.config P).queues u q) ∧
        (m2.config P).alive p = false := by
      rw [eq1, eq2]
      exact fullStopCompare P (preK.config P) (preK.lastTickIdx + 1) (preK.lastTime + U.a)
        (fun _ _ => 0) p
    let c1 := runHolds U tr (k + 2) acts1
    let c2 := runHolds U tr (k + 2) acts2
    have hm_idx : m2.lastTickIdx = m1.lastTickIdx := by simp [m1, m2, runHolds_lastTickIdx]
    have hm_time : m2.lastTime = m1.lastTime := by simp [m1, m2, runHolds_lastTime]
    have hagree : ∀ u : Fin n,
        (c1.config P).alive u = (c2.config P).alive u ∧
        ((c1.config P).alive u = true → (c1.config P).loc u = (c2.config P).loc u) ∧
        (∀ w, (c1.config P).queues u w = (c2.config P).queues u w) := by
      have unequal : k + 1 ≠ k := by omega
      have l : c1 = .snoc m1 ⟨m1.lastTime + U.a, fun _ _ => 0, fun i =>
          if i = p then .crash 0 else .step⟩ := by
        change Trace.snoc m1 ⟨_, _, acts1 (k + 1)⟩ = _
        simp [acts1, m1]
      have r : c2 = .snoc m2 ⟨m2.lastTime + U.a, fun _ _ => 0, fun _ => .step⟩ := by
        change Trace.snoc m2 ⟨_, _, acts2 (k + 1)⟩ = _
        simp [acts2, m2]
      rw [l, r]
      simpa only [Trace.config, hm_idx, hm_time] using
        afterEmptyStop P (m1.config P) (m2.config P) (m1.lastTickIdx + 1)
          (m1.lastTime + U.a) p midView.1 midView.2.1 midView.2.2
    have hc_idx : c1.lastTickIdx = c2.lastTickIdx := by simp [c1, c2, runHolds_lastTickIdx]
    have hc_time : c1.lastTime = c2.lastTime := by simp [c1, c2, runHolds_lastTime]
    have htail_eq : ∀ u : Fin n,
        ((runHolds U (replaceLastAct tr (fun _ => .step)) (m - 1) acts1).config P).alive u =
          ((runHolds U (replaceLastAct tr (fun _ => .step)) (m - 1) acts2).config P).alive u ∧
        (((runHolds U (replaceLastAct tr (fun _ => .step)) (m - 1) acts1).config P).alive u = true →
          ((runHolds U (replaceLastAct tr (fun _ => .step)) (m - 1) acts1).config P).loc u =
            ((runHolds U (replaceLastAct tr (fun _ => .step)) (m - 1) acts2).config P).loc u) ∧
        (∀ w, ((runHolds U (replaceLastAct tr (fun _ => .step)) (m - 1) acts1).config P).queues u w =
          ((runHolds U (replaceLastAct tr (fun _ => .step)) (m - 1) acts2).config P).queues u w) := by
      intro u
      rw [hbase, hsplit,
        runHolds_add U tr (k + 2) ((m - 1) - (k + 2)) acts1,
        runHolds_add U tr (k + 2) ((m - 1) - (k + 2)) acts2]
      have hres := runHolds_proc_agree P U hc_idx hc_time ((m - 1) - (k + 2))
        (hagree u).1 (hagree u).2.1
        (fun idx _ => by
          have h1 : k + 2 + idx ≠ k + 1 := by omega
          have h2 : k + 2 + idx ≠ k := by omega
          change acts1 (k + 2 + idx) u = acts2 (k + 2 + idx) u
          simp [acts1, acts2, h1, h2])
      exact ⟨hres.1, hres.2.1, fun w => hres.2.2 w ((hagree u).2.2 w)⟩
    apply drainTick_blockLink hBT1 hBT2
    · simp [runHolds_lastTickIdx, replaceLastAct]
    · simp [runHolds_lastTime, replaceLastAct]
    · intro q _; exact (htail_eq q).1
    · intro q _ ha; exact (htail_eq q).2.1 ha
    · intro u q _; exact (htail_eq u).2.2 q

/-- Chain walking down all crash prefixes of process `p` at local tick `s`. -/
theorem crash_prefLen_chain {P : LocalProgram n S M} {U : UncertaintyParams} {m r : ℕ}
    (hm1 : 1 ≤ m) (hm_lt : ((m - 1 : ℕ) : ℝ) * U.a < U.d)
    {tr : Trace n} (hBT : BlockTrace P U m r tr) (p : Fin n) (s j : ℕ)
    (hs : s < m) (hj : j ≤ (nomSendsAt P U tr p s).length) :
    BlockChain P U m (r + 1)
      (blockCrashAt P U m tr p s j)
      (blockCrashAt P U m tr p s 0) := by
  induction j with
  | zero =>
    exact .refl (blockCrashAt_blockTrace hm1 hm_lt hBT p s 0 hs (Nat.zero_le _))
  | succ k ih =>
    obtain ⟨e, hlink⟩ := crash_step_prefLen hm1 hm_lt hBT p s k hs hj
    exact .trans (.edge hlink) (ih (Nat.le_of_lt hj))

/-- Full silencing chain from `blockClean` to `blockCrashAt p 0 0`. -/
theorem clean_to_silence_chain {P : LocalProgram n S M} {U : UncertaintyParams} {m r : ℕ}
    (hm1 : 1 ≤ m) (hm_lt : ((m - 1 : ℕ) : ℝ) * U.a < U.d)
    {tr : Trace n} (hBT : BlockTrace P U m r tr) (p : Fin n) :
    BlockChain P U m (r + 1)
      (blockClean P U m tr)
      (blockCrashAt P U m tr p 0 0) := by
  have walk : ∀ s : ℕ, s < m →
      BlockChain P U m (r + 1)
        (blockCrashAt P U m tr p s (nomSendsAt P U tr p s).length)
        (blockCrashAt P U m tr p 0 0) := by
    intro s hs
    induction s with
    | zero => exact crash_prefLen_chain hm1 hm_lt hBT p 0 _ hs (le_refl _)
    | succ k ih =>
      exact .trans
        (crash_prefLen_chain hm1 hm_lt hBT p (k + 1) _ hs (le_refl _))
        (.trans (.edge (crash_step_tick hm1 hm_lt hBT p k hs)) (ih (by omega)))
  exact .trans
    (.edge (blockClean_to_lastCrash hm1 hm_lt hBT p))
    (walk (m - 1) (by omega))

/-- Silencing the exceptional process `p` in two linked traces `A, B` produces a depth-`(r + 1)`
    `BlockLink` at `p`. -/
theorem silence_blockLink {P : LocalProgram n S M} {U : UncertaintyParams} {m r : ℕ}
    (hm1 : 1 ≤ m) (hm_lt : ((m - 1 : ℕ) : ℝ) * U.a < U.d)
    {A B : Trace n} {p : Fin n} (hLink : BlockLink P U m r A B p) :
    BlockLink P U m (r + 1)
      (blockCrashAt P U m A p 0 0)
      (blockCrashAt P U m B p 0 0) p := by
  have hBT1 := blockCrashAt_blockTrace hm1 hm_lt hLink.left p 0 0 (by omega) (Nat.zero_le _)
  have hBT2 := blockCrashAt_blockTrace hm1 hm_lt hLink.right p 0 0 (by omega) (Nat.zero_le _)
  let act0 : Fin n → ProcAction := fun i => if i = p then .crash 0 else .step
  let bA := replaceLastAct A act0
  let bB := replaceLastAct B act0
  have hbIdx : bA.lastTickIdx = bB.lastTickIdx := by
    simp [bA, bB, replaceLastAct, hLink.left.tickIdx, hLink.right.tickIdx]
  have hbTime : bA.lastTime = bB.lastTime := by
    simp [bA, bB, replaceLastAct, hLink.left.time, hLink.right.time]
  have hagree : ∀ u : Fin n,
      (bA.config P).alive u = (bB.config P).alive u ∧
      ((bA.config P).alive u = true → (bA.config P).loc u = (bB.config P).loc u) ∧
      (∀ w, (bA.config P).queues u w = (bB.config P).queues u w) := by
    intro u
    by_cases hu : u = p
    · subst hu
      have hdA : (bA.config P).alive u = false := by
        simp only [bA, replaceLastAct, Trace.config_replaceLast, applyTick, act0, ite_true]
        cases (A.preConfig P).alive u <;> rfl
      have hdB : (bB.config P).alive u = false := by
        simp only [bB, replaceLastAct, Trace.config_replaceLast, applyTick, act0, ite_true]
        cases (B.preConfig P).alive u <;> rfl
      refine ⟨hdA.trans hdB.symm, fun ha => by simp [hdA] at ha, ?_⟩
      intro w
      have hqA : (bA.config P).queues u w = [] := by
        simp only [bA, replaceLastAct, Trace.config_replaceLast, applyTick, act0, procEmitted,
          ite_true]
        have hold : ((A.preConfig P).queues u w).drop (A.lastTick.deliv u w) = [] :=
          hLink.left.cleanOld u w
        rw [hold]
        cases (A.preConfig P).alive u <;> simp [List.take]
      have hqB : (bB.config P).queues u w = [] := by
        simp only [bB, replaceLastAct, Trace.config_replaceLast, applyTick, act0, procEmitted,
          ite_true]
        have hold : ((B.preConfig P).queues u w).drop (B.lastTick.deliv u w) = [] :=
          hLink.right.cleanOld u w
        rw [hold]
        cases (B.preConfig P).alive u <;> simp [List.take]
      rw [hqA, hqB]
    · have hA_eq : (bA.config P).alive u = (A.config P).alive u ∧
          (bA.config P).loc u = (A.config P).loc u ∧
          (∀ w, (bA.config P).queues u w = (A.config P).queues u w) :=
        replaceLastAct_local (by simp [act0, hu, hLink.left.noLastCrash u])
      have hB_eq : (bB.config P).alive u = (B.config P).alive u ∧
          (bB.config P).loc u = (B.config P).loc u ∧
          (∀ w, (bB.config P).queues u w = (B.config P).queues u w) :=
        replaceLastAct_local (by simp [act0, hu, hLink.right.noLastCrash u])
      refine ⟨by rw [hA_eq.1, hB_eq.1]; exact hLink.alive_eq u hu,
        fun ha => by rw [hA_eq.2.1, hB_eq.2.1]; exact hLink.loc_eq u hu (hA_eq.1.symm.trans ha),
        fun w => by rw [hA_eq.2.2 w, hB_eq.2.2 w]; exact hLink.queues_eq u hu w⟩
  apply drainTick_blockLink hBT1 hBT2
  · simpa only [runHolds_lastTickIdx] using congrArg (· + (m - 1)) hbIdx
  · simpa only [runHolds_lastTime] using congrArg (· + ((m - 1 : ℕ) : ℝ) * U.a) hbTime
  · intro q _
    exact (runHolds_proc_agree P U hbIdx hbTime (m - 1) (hagree q).1 (hagree q).2.1
      (fun _ _ => rfl)).1
  · intro q _ ha
    exact (runHolds_proc_agree P U hbIdx hbTime (m - 1) (hagree q).1 (hagree q).2.1
      (fun _ _ => rfl)).2.1 ha
  · intro u q _
    exact (runHolds_proc_agree P U hbIdx hbTime (m - 1) (hagree u).1 (hagree u).2.1
      (fun _ _ => rfl)).2.2 q ((hagree u).2.2 q)

theorem lift_blockLink {P : LocalProgram n S M} {U : UncertaintyParams} {m r : ℕ}
    (hm1 : 1 ≤ m) (hm_lt : ((m - 1 : ℕ) : ℝ) * U.a < U.d)
    {A B : Trace n} {p : Fin n} (hLink : BlockLink P U m r A B p) :
    BlockChain P U m (r + 1) (blockClean P U m A) (blockClean P U m B) :=
  .trans (clean_to_silence_chain hm1 hm_lt hLink.left p)
    (.trans (.edge (silence_blockLink hm1 hm_lt hLink))
      ((clean_to_silence_chain hm1 hm_lt hLink.right p).symm))

theorem lift_blockChain {P : LocalProgram n S M} {U : UncertaintyParams} {m r : ℕ}
    (hm1 : 1 ≤ m) (hm_lt : ((m - 1 : ℕ) : ℝ) * U.a < U.d)
    {A B : Trace n} (hChain : BlockChain P U m r A B) :
    BlockChain P U m (r + 1) (blockClean P U m A) (blockClean P U m B) := by
  induction hChain with
  | refl hA => exact .refl (blockClean_blockTrace hm1 hm_lt hA)
  | edge hLink => exact lift_blockLink hm1 hm_lt hLink
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

/-- Depth-`0` failure-free trace at time `0` with simultaneous input `input`. -/
def initTrace (input : Fin n → Bool) : Trace n :=
  .first input ⟨0, fun _ _ => 0, fun _ => .step⟩

/-- Iterate `r` clean uniform-delivery blocks starting from `initTrace input`. -/
def cleanBlockIter (P : LocalProgram n S M) (U : UncertaintyParams) (m : ℕ)
    (input : Fin n → Bool) : ℕ → Trace n
  | 0 => initTrace input
  | r + 1 => blockClean P U m (cleanBlockIter P U m input r)

theorem initTrace_blockTrace (P : LocalProgram n S M) (U : UncertaintyParams) (m : ℕ)
    (input : Fin n → Bool) :
    BlockTrace P U m 0 (initTrace input) where
  legal := by
    refine ⟨rfl, fun _ _ => le_refl _, ?_, ?_, ?_⟩
    · intro _ _ msg hmsg; simp [List.take] at hmsg
    · intro _ _ msg hmsg; simp [initConfig, List.drop] at hmsg
    · intro _ _ _ h; cases h
  tickIdx := by simp [initTrace, Trace.lastTickIdx]
  time := by simp [initTrace, Trace.lastTime]
  cleanOld _ _ := rfl
  noLastCrash _ := rfl
  budget := by
    have hcs : crashedSet ((initTrace input).config P) = ∅ := by
      ext i
      simp [mem_crashedSet, initTrace, Trace.config, applyTick, initConfig]
    rw [hcs]
    exact Nat.zero_le _

theorem cleanBlockIter_blockTrace (P : LocalProgram n S M) (U : UncertaintyParams) {m : ℕ}
    (hm1 : 1 ≤ m) (hm_lt : ((m - 1 : ℕ) : ℝ) * U.a < U.d)
    (input : Fin n → Bool) (r : ℕ) :
    BlockTrace P U m r (cleanBlockIter P U m input r) := by
  induction r with
  | zero => exact initTrace_blockTrace P U m input
  | succ r ih => exact blockClean_blockTrace hm1 hm_lt ih

theorem cleanBlockIter_input (P : LocalProgram n S M) (U : UncertaintyParams) (m : ℕ)
    (input : Fin n → Bool) (r : ℕ) :
    (cleanBlockIter P U m input r).input = input := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [cleanBlockIter, blockClean, blockExtend_input, ih]

theorem cleanBlockIter_alive (P : LocalProgram n S M) (U : UncertaintyParams) {m : ℕ}
    (hm1 : 1 ≤ m) (hm_lt : ((m - 1 : ℕ) : ℝ) * U.a < U.d)
    (input : Fin n → Bool) (r : ℕ) (i : Fin n) :
    ((cleanBlockIter P U m input r).config P).alive i = true := by
  induction r with
  | zero => simp [cleanBlockIter, initTrace, Trace.config, applyTick, initConfig]
  | succ r ih =>
    simp only [cleanBlockIter]
    rw [blockClean_alive (cleanBlockIter_blockTrace P U hm1 hm_lt input r)]
    exact ih

def firstBits (n j : ℕ) (i : Fin n) : Bool := decide (i.val < j)

theorem initial_blockChain (P : LocalProgram n S M) (U : UncertaintyParams) (m : ℕ) :
    BlockChain P U m 0 (initTrace (fun _ => false)) (initTrace (fun _ => true)) := by
  have h0 : firstBits n 0 = fun _ => false := by funext i; simp [firstBits]
  have hn : firstBits n n = fun _ => true := by funext i; simp [firstBits, i.isLt]
  have upto : ∀ j ≤ n,
      BlockChain P U m 0 (initTrace (firstBits n 0)) (initTrace (firstBits n j)) := by
    intro j hj
    induction j with
    | zero => exact .refl (initTrace_blockTrace P U m _)
    | succ k ih =>
      refine .trans (ih (by omega)) (.edge (p := ⟨k, by omega⟩) ?_)
      have hbit : ∀ q : Fin n, q ≠ ⟨k, by omega⟩ → firstBits n k q = firstBits n (k + 1) q := by
        intro q hq
        have hne : q.val ≠ k := fun heq => hq (Fin.ext heq)
        simp only [firstBits]
        have iff : q.val < k ↔ q.val < k + 1 := by omega
        exact decide_eq_decide.mpr iff
      refine ⟨initTrace_blockTrace P U m _, initTrace_blockTrace P U m _, ?_, ?_, ?_⟩
      · intro q _; simp [initTrace, Trace.config, applyTick, initConfig]
      · intro q hq _
        simp [initTrace, Trace.config, applyTick, initConfig, procTickOutput,
          deliveredInbox_zero, hbit q hq]
      · intro u hu q
        simp [initTrace, Trace.config, applyTick, initConfig, procEmitted, procTickOutput,
          deliveredInbox_zero, hbit u hu]
  simpa only [h0, hn] using upto n (le_refl n)

/-- Inductive uniform-delivery chain at depth `r` from failure-free all-`false` to all-`true`. -/
theorem block_chain (P : LocalProgram n S M) (U : UncertaintyParams) {m : ℕ}
    (hm1 : 1 ≤ m) (hm_lt : ((m - 1 : ℕ) : ℝ) * U.a < U.d) (r : ℕ) :
    BlockChain P U m r (cleanBlockIter P U m (fun _ => false) r)
      (cleanBlockIter P U m (fun _ => true) r) := by
  induction r with
  | zero => exact initial_blockChain P U m
  | succ r ih => exact lift_blockChain hm1 hm_lt ih

/-! ## Section 6: Valence, Maximal Bivalent Prefix, Delivery Mixing, and `no_strict_deadline` -/

/-- `tr` has fast failure-free valence `v` if some legal failure-free fast extension decides `v`. -/
def HasValence (P : LocalProgram n S M) (U : UncertaintyParams) (tr : Trace n) (v : Bool) : Prop :=
  ∃ ext, FastFFExt P U tr ext ∧
    ∃ i d, (ext.config P).alive i = true ∧ ((ext.config P).loc i).latched = some d ∧ d.value = v

/-- `tr` is bivalent if it admits both `false`-deciding and `true`-deciding fast extensions. -/
def Bivalent (P : LocalProgram n S M) (U : UncertaintyParams) (tr : Trace n) : Prop :=
  HasValence P U tr false ∧ HasValence P U tr true

theorem HasValence.of_ext {P : LocalProgram n S M} {U : UncertaintyParams}
    {base mid : Trace n} {v : Bool}
    (hext : FastFFExt P U base mid) (hv : HasValence P U mid v) :
    HasValence P U base v := by
  obtain ⟨ext, hext2, hdec⟩ := hv
  exact ⟨ext, hext.trans hext2, hdec⟩

theorem exists_valence {P : LocalProgram n S M} {U : UncertaintyParams} {f : ℕ}
    (hSolves : Solves P U f) (hfn : f < n)
    {tr : Trace n} (hL : LegalTrace P U tr) (hcard : (crashedSet (tr.config P)).card ≤ f) :
    ∃ v, HasValence P U tr v := by
  obtain ⟨ext, hext, hge⟩ := exists_fastFFExt_ge hL (strictDeadline U f)
  have hcard' : (crashedSet (ext.config P)).card ≤ f := by
    rw [hext.crashedSet_eq]; exact hcard
  obtain ⟨w, hw⟩ := exists_outsider (lt_of_le_of_lt hcard' hfn)
  have halive : (ext.config P).alive w = true := by
    cases ha : (ext.config P).alive w
    · exact False.elim (hw (mem_crashedSet.mpr ha))
    · rfl
  obtain ⟨d, hlat, _⟩ := hSolves.termination ext (hext.legal hL) hcard' hge w halive
  exact ⟨d.value, ext, hext, w, d, halive, hlat, rfl⟩

theorem valence_eq_of_uniform {P : LocalProgram n S M} {U : UncertaintyParams} {f : ℕ}
    (hSolves : Solves P U f)
    {tr : Trace n} (hL : LegalTrace P U tr)
    {v : Bool} (hinp : ∀ i, tr.input i = v) (halive : ∀ i, (tr.config P).alive i = true)
    {w : Bool} (hw : HasValence P U tr w) :
    w = v := by
  obtain ⟨ext, hext, i, d, _, hlat, rfl⟩ := hw
  exact hSolves.validity ext v (hext.legal hL)
    (fun j => by rw [hext.input_eq]; exact hinp j)
    (fun j => by rw [hext.alive_eq]; exact halive j) i d hlat

theorem not_bivalent_of_latched {P : LocalProgram n S M} {U : UncertaintyParams} {f : ℕ}
    (hSolves : Solves P U f)
    {tr : Trace n} (hL : LegalTrace P U tr) (hcard : (crashedSet (tr.config P)).card ≤ f)
    {i : Fin n} {d : DecisionRecord}
    (halive : (tr.config P).alive i = true) (hlat : ((tr.config P).loc i).latched = some d) :
    ¬ Bivalent P U tr := by
  intro ⟨h0, h1⟩
  have hval : ∀ v, HasValence P U tr v → v = d.value := by
    intro v ⟨ext, hext, j, dj, hjAlive, hjLat, hv⟩
    have hiAlive : (ext.config P).alive i = true := by rw [hext.alive_eq]; exact halive
    have hiLat := hext.latched_some hlat
    have hcard' : (crashedSet (ext.config P)).card ≤ f := by rw [hext.crashedSet_eq]; exact hcard
    exact hv.symm.trans (hSolves.agreement ext (hext.legal hL) hcard' j i dj d hjAlive hiAlive hjLat hiLat)
  have e0 := hval false h0
  have e1 := hval true h1
  cases h : d.value <;> simp [h] at e0 e1

theorem not_bivalent_of_ge_deadline {P : LocalProgram n S M} {U : UncertaintyParams} {f : ℕ}
    (hSolves : Solves P U f) (hfn : f < n)
    {tr : Trace n} (hL : LegalTrace P U tr) (hcard : (crashedSet (tr.config P)).card ≤ f)
    (hge : strictDeadline U f ≤ tr.lastTime) :
    ¬ Bivalent P U tr := by
  obtain ⟨w, hw⟩ := exists_outsider (lt_of_le_of_lt hcard hfn)
  have halive : (tr.config P).alive w = true := by
    cases ha : (tr.config P).alive w
    · exact False.elim (hw (mem_crashedSet.mpr ha))
    · rfl
  obtain ⟨d, hlat, _⟩ := hSolves.termination tr hL hcard hge w halive
  exact not_bivalent_of_latched hSolves hL hcard halive hlat

/-- Corollary of `synchronized_cut_replay`: two cut-indistinguishable traces at `≥ (f - 1) * d`
    cannot have opposite univalent outcomes. -/
theorem not_opposite_univalent_of_cutIndist {P : LocalProgram n S M} {U : UncertaintyParams} {f : ℕ}
    (hSolves : Solves P U f) (hfn : f < n)
    {A B : Trace n} {F : Finset (Fin n)}
    (hCut : CutIndist P U f A B F)
    (hcut_ge : ((f - 1 : ℕ) : ℝ) * U.d ≤ A.lastTime)
    (hA : ¬ HasValence P U A true) (hB : ¬ HasValence P U B false) :
    False := by
  obtain ⟨extA, extB, w, v, _, hextA, hextB, halA, halB, ⟨dA, hlatA, hvA⟩, ⟨dB, hlatB, hvB⟩⟩ :=
    synchronized_cut_replay hSolves hfn hCut hcut_ge
  cases v
  · exact hB ⟨extB, hextB, w, dB, halB, hlatB, hvB⟩
  · exact hA ⟨extA, hextA, w, dA, halA, hlatA, hvA⟩

/-- Every depth-`(f - 1)` chain from a `¬ true`-valent trace to a `¬ false`-valent trace must
    contain a bivalent trace. -/
theorem exists_bivalent_of_blockChain {P : LocalProgram n S M} {U : UncertaintyParams} {m f : ℕ}
    (hSolves : Solves P U f) (hf1 : 1 ≤ f) (hfn : f < n)
    (hm_ge : U.d ≤ (m : ℝ) * U.a)
    {X Y : Trace n} (hChain : BlockChain P U m (f - 1) X Y)
    (hX : ¬ HasValence P U X true) (hY : ¬ HasValence P U Y false) :
    ∃ Z : Trace n,
      LegalTrace P U Z ∧
      (crashedSet (Z.config P)).card ≤ f - 1 ∧
      ((f - 1 : ℕ) : ℝ) * U.d ≤ Z.lastTime ∧
      Bivalent P U Z := by
  have htime_ge : ∀ Z, BlockTrace P U m (f - 1) Z → ((f - 1 : ℕ) : ℝ) * U.d ≤ Z.lastTime := by
    intro Z hBT
    rw [hBT.time]
    have hmul : ((f - 1 : ℕ) : ℝ) * U.d ≤ ((f - 1 : ℕ) : ℝ) * ((m : ℝ) * U.a) :=
      mul_le_mul_of_nonneg_left hm_ge (Nat.cast_nonneg _)
    have hcast : (((f - 1) * m : ℕ) : ℝ) * U.a = ((f - 1 : ℕ) : ℝ) * ((m : ℝ) * U.a) := by
      push_cast; ring
    linarith
  induction hChain with
  | @refl A hBT =>
    obtain ⟨v, hv⟩ := exists_valence hSolves hfn hBT.legal (by have := hBT.budget; omega)
    cases v
    · exact False.elim (hY hv)
    · exact False.elim (hX hv)
  | @edge A B p hLink =>
    exact False.elim (not_opposite_univalent_of_cutIndist hSolves hfn
      (hLink.toCutIndist hf1) (htime_ge A hLink.left) hX hY)
  | @trans A M B _ _ ih₁ ih₂ =>
    by_cases hM0 : HasValence P U M false
    · by_cases hM1 : HasValence P U M true
      · -- `M` is bivalent; extract `BlockTrace` for `M` from the left chain
        rename_i c₁ _
        have hBTM := c₁.rightBlock
        exact ⟨M, hBTM.legal, hBTM.budget, htime_ge M hBTM, ⟨hM0, hM1⟩⟩
      · exact ih₂ hM1 hY
    · exact ih₁ hX hM0

/-- Bounded-tick induction producing a maximal bivalent fast-extended prefix `Q`. -/
theorem exists_maximal_bivalent {P : LocalProgram n S M} {U : UncertaintyParams} {f : ℕ}
    (hSolves : Solves P U f) (hfn : f < n)
    {Z : Trace n} (hL : LegalTrace P U Z)
    (hcard : (crashedSet (Z.config P)).card ≤ f - 1)
    (hge : ((f - 1 : ℕ) : ℝ) * U.d ≤ Z.lastTime)
    (hbiv : Bivalent P U Z) :
    ∃ Q : Trace n,
      LegalTrace P U Q ∧
      (crashedSet (Q.config P)).card ≤ f - 1 ∧
      ((f - 1 : ℕ) : ℝ) * U.d ≤ Q.lastTime ∧
      Bivalent P U Q ∧
      (∀ tk : TickSpec n,
        tk.time = Q.lastTime + U.a →
        (∀ i, tk.act i = .step) →
        LegalTickBody P U (Q.config P) tk →
        ¬ Bivalent P U (.snoc Q tk)) := by
  obtain ⟨rem, hrem⟩ := exists_nat_mul_ge U.ha Z.lastTime (strictDeadline U f)
  revert Z
  induction rem with
  | zero =>
    intro Z hL hcard _ hbiv hrem
    simp only [Nat.cast_zero, zero_mul, add_zero] at hrem
    exact False.elim (not_bivalent_of_ge_deadline hSolves hfn hL (by omega) hrem hbiv)
  | succ k ih =>
    intro Z hL hcard hge hbiv hrem
    by_cases hex : ∃ tk : TickSpec n,
        tk.time = Z.lastTime + U.a ∧
        (∀ i, tk.act i = .step) ∧
        LegalTickBody P U (Z.config P) tk ∧
        Bivalent P U (.snoc Z tk)
    · obtain ⟨tk, htime, hact, hbody, hbiv'⟩ := hex
      have hL' : LegalTrace P U (.snoc Z tk) :=
        ⟨hL, by linarith, by linarith [U.hab], hbody⟩
      have hcard' : (crashedSet ((Trace.snoc Z tk).config P)).card ≤ f - 1 := by
        have heq : crashedSet ((Trace.snoc Z tk).config P) = crashedSet (Z.config P) := by
          ext i
          simp only [mem_crashedSet, Trace.config]
          rw [applyTick_alive_eq_of_step _ _ _ _ hact]
        rw [heq]; exact hcard
      have hge' : ((f - 1 : ℕ) : ℝ) * U.d ≤ (Trace.snoc Z tk).lastTime := by
        change _ ≤ tk.time
        rw [htime]
        linarith [U.ha]
      have hrem' : strictDeadline U f ≤ (Trace.snoc Z tk).lastTime + (k : ℝ) * U.a := by
        change _ ≤ tk.time + _
        rw [htime]
        have hcast : ((k + 1 : ℕ) : ℝ) * U.a = U.a + (k : ℝ) * U.a := by push_cast; ring
        rw [hcast] at hrem
        linarith
      exact ih hL' hcard' hge' hbiv' hrem'
    · push Not at hex
      exact ⟨Z, hL, hcard, hge, hbiv, hex⟩

/-- Mix two legal 1-tick fast extensions of `Q` one recipient at a time. -/
def mixTick (tk₀ tk₁ : TickSpec n) (j : ℕ) : TickSpec n where
  time := tk₀.time
  deliv u q := if q.val < j then tk₁.deliv u q else tk₀.deliv u q
  act _ := .step

theorem mixTick_legal {P : LocalProgram n S M} {U : UncertaintyParams} {Q : Trace n}
    {tk₀ tk₁ : TickSpec n}
    (htime : tk₁.time = tk₀.time)
    (hb₀ : LegalTickBody P U (Q.config P) tk₀)
    (hb₁ : LegalTickBody P U (Q.config P) tk₁) (j : ℕ) :
    LegalTickBody P U (Q.config P) (mixTick tk₀ tk₁ j) where
  deliv_le u q := by
    simp only [mixTick]
    split_ifs
    · exact hb₁.deliv_le u q
    · exact hb₀.deliv_le u q
  recv_strict u q m hm := by
    simp only [mixTick] at hm ⊢
    split_ifs at hm
    · rw [← htime]; exact hb₁.recv_strict u q m hm
    · exact hb₀.recv_strict u q m hm
  delay_bound u q m hm := by
    simp only [mixTick] at hm ⊢
    split_ifs at hm
    · rw [← htime]; exact hb₁.delay_bound u q m hm
    · exact hb₀.delay_bound u q m hm
  crash_le _ _ _ h := by simp [mixTick] at h

theorem mixTick_cutIndist {P : LocalProgram n S M} {U : UncertaintyParams} {f : ℕ}
    (hf1 : 1 ≤ f) {Q : Trace n} (hLQ : LegalTrace P U Q)
    (hcard : (crashedSet (Q.config P)).card ≤ f - 1)
    {tk₀ tk₁ : TickSpec n}
    (ht0 : tk₀.time = Q.lastTime + U.a) (ht1 : tk₁.time = Q.lastTime + U.a)
    (hb₀ : LegalTickBody P U (Q.config P) tk₀)
    (hb₁ : LegalTickBody P U (Q.config P) tk₁)
    {j : ℕ} (hj : j < n) :
    CutIndist P U f
      (.snoc Q (mixTick tk₀ tk₁ j))
      (.snoc Q (mixTick tk₀ tk₁ (j + 1)))
      (insert ⟨j, hj⟩ (crashedSet (Q.config P))) := by
  have hteq : tk₁.time = tk₀.time := ht1.trans ht0.symm
  have hLj : LegalTrace P U (.snoc Q (mixTick tk₀ tk₁ j)) :=
    ⟨hLQ, by simp [mixTick, ht0], by simp [mixTick, ht0]; linarith [U.hab],
      mixTick_legal hteq hb₀ hb₁ j⟩
  have hLj1 : LegalTrace P U (.snoc Q (mixTick tk₀ tk₁ (j + 1))) :=
    ⟨hLQ, by simp [mixTick, ht0], by simp [mixTick, ht0]; linarith [U.hab],
      mixTick_legal hteq hb₀ hb₁ (j + 1)⟩
  have hdeliv_ne : ∀ u (q : Fin n), q ≠ ⟨j, hj⟩ →
      (mixTick tk₀ tk₁ j).deliv u q = (mixTick tk₀ tk₁ (j + 1)).deliv u q := by
    intro u q hq
    have hne : q.val ≠ j := fun heq => hq (Fin.ext heq)
    have hiff : q.val < j ↔ q.val < j + 1 := by omega
    simp [mixTick, hiff]
  have hinbox_ne : ∀ q : Fin n, q ≠ ⟨j, hj⟩ →
      deliveredInbox (Q.config P) (mixTick tk₀ tk₁ j).deliv q =
      deliveredInbox (Q.config P) (mixTick tk₀ tk₁ (j + 1)).deliv q := by
    intro q hq
    unfold deliveredInbox
    apply concatMap_congr
    intro u _
    rw [hdeliv_ne u q hq]
  refine ⟨hLj, hLj1, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hins := Finset.card_insert_le (⟨j, hj⟩ : Fin n) (crashedSet (Q.config P))
    omega
  · intro i hi
    simp only [Trace.config] at hi
    rw [applyTick_alive_eq_of_step _ _ _ _ (fun _ => rfl)] at hi
    exact Finset.mem_insert_of_mem (mem_crashedSet.mpr hi)
  · intro i hi
    simp only [Trace.config] at hi
    rw [applyTick_alive_eq_of_step _ _ _ _ (fun _ => rfl)] at hi
    exact Finset.mem_insert_of_mem (mem_crashedSet.mpr hi)
  · intro q hq
    have hqp : q ≠ ⟨j, hj⟩ := fun heq => hq (heq ▸ Finset.mem_insert_self _ _)
    simp only [Trace.config, applyTick, mixTick, procTickOutput]
    have hin := hinbox_ne q hqp
    simp only [mixTick] at hin
    rw [hin]
  · intro u q hq
    have hqp : q ≠ ⟨j, hj⟩ := fun heq => hq (heq ▸ Finset.mem_insert_self _ _)
    simp only [oldQueue, Trace.preConfig_snoc, Trace.lastTick]
    rw [hdeliv_ne u q hqp]
  · intro u q hu _
    have hup : u ≠ ⟨j, hj⟩ := fun heq => hu (heq ▸ Finset.mem_insert_self _ _)
    simp only [freshQueue, Trace.preConfig_snoc, Trace.lastTick, Trace.lastTime,
      procEmitted, mixTick, procTickOutput]
    have hin := hinbox_ne u hup
    simp only [mixTick] at hin
    rw [hin]

/-- **Main Impossibility Theorem (ADLS JACM 1994, §6)**:
    For any arbitrary deterministic `LocalProgram`, finite `n`, `1 ≤ f < n`, and timing uncertainty
    parameters `0 < a ≤ min(b, d)`, no protocol solves `f`-crash consensus with strict decision
    deadline `(f - 1) * d + (b / a) * d`. -/
theorem no_strict_deadline {n f : ℕ} {S : Type u} {M : Type v}
    (P : LocalProgram n S M) (U : UncertaintyParams)
    (hf1 : 1 ≤ f) (hfn : f < n) :
    ¬ Solves P U f := by
  intro hSolves
  obtain ⟨m, hm1, hm_lt, hm_ge⟩ := exists_block_ticks U
  let A0 := cleanBlockIter P U m (fun _ => false) (f - 1)
  let A1 := cleanBlockIter P U m (fun _ => true) (f - 1)
  have hChain := block_chain P U hm1 hm_lt (f - 1)
  have hBT0 := cleanBlockIter_blockTrace P U hm1 hm_lt (fun _ => false) (f - 1)
  have hBT1 := cleanBlockIter_blockTrace P U hm1 hm_lt (fun _ => true) (f - 1)
  have hA0_not1 : ¬ HasValence P U A0 true := by
    intro h
    have heq := valence_eq_of_uniform hSolves hBT0.legal
      (fun i => by rw [cleanBlockIter_input])
      (cleanBlockIter_alive P U hm1 hm_lt (fun _ => false) (f - 1)) h
    cases heq
  have hA1_not0 : ¬ HasValence P U A1 false := by
    intro h
    have heq := valence_eq_of_uniform hSolves hBT1.legal
      (fun i => by rw [cleanBlockIter_input])
      (cleanBlockIter_alive P U hm1 hm_lt (fun _ => true) (f - 1)) h
    cases heq
  obtain ⟨Z, hLZ, hcardZ, hgeZ, hbivZ⟩ :=
    exists_bivalent_of_blockChain hSolves hf1 hfn hm_ge hChain hA0_not1 hA1_not0
  obtain ⟨Q, hLQ, hcardQ, hgeQ, hbivQ, hmaxQ⟩ :=
    exists_maximal_bivalent hSolves hfn hLZ hcardZ hgeZ hbivZ
  -- Peel one fast tick from both a `false`-deciding and a `true`-deciding extension of `Q`
  have peel : ∀ v : Bool, HasValence P U Q v →
      ∃ tk : TickSpec n,
        tk.time = Q.lastTime + U.a ∧
        (∀ i, tk.act i = .step) ∧
        LegalTickBody P U (Q.config P) tk ∧
        HasValence P U (.snoc Q tk) v := by
    intro v ⟨ext, hext, i, d, halive, hlat, hv⟩
    rcases hext.eq_or_first_step with rfl | ⟨tk, ht, ha, hb, hext'⟩
    · exact False.elim (not_bivalent_of_latched hSolves hLQ (by omega) halive hlat hbivQ)
    · exact ⟨tk, ht, ha, hb, ext, hext', i, d, halive, hlat, hv⟩
  obtain ⟨tk₀, ht0, ha0, hb0, hv0⟩ := peel false hbivQ.1
  obtain ⟨tk₁, ht1, ha1, hb1, hv1⟩ := peel true hbivQ.2
  have hteq : tk₁.time = tk₀.time := ht1.trans ht0.symm
  have hmix0 : mixTick tk₀ tk₁ 0 = tk₀ := by
    cases tk₀ with
    | mk t d a =>
      simp only [mixTick]
      congr 1
      funext i
      exact (ha0 i).symm
  have hmixn : mixTick tk₀ tk₁ n = tk₁ := by
    cases tk₁ with
    | mk t d a =>
      simp only [mixTick] at hteq ⊢
      congr 1
      · exact hteq.symm
      · funext u q
        simp [q.isLt]
      · funext i
        exact (ha1 i).symm
  have hM0_not1 : ¬ HasValence P U (.snoc Q (mixTick tk₀ tk₁ 0)) true := by
    rw [hmix0]
    intro h1
    exact hmaxQ tk₀ ht0 ha0 hb0 ⟨hv0, h1⟩
  have hMn_not0 : ¬ HasValence P U (.snoc Q (mixTick tk₀ tk₁ n)) false := by
    rw [hmixn]
    intro h0
    exact hmaxQ tk₁ ht1 ha1 hb1 ⟨h0, hv1⟩
  have hMn_has1 : HasValence P U (.snoc Q (mixTick tk₀ tk₁ n)) true := by
    rw [hmixn]; exact hv1
  obtain ⟨j, hj, hnot1_j, hhas1_j1⟩ :=
    discrete_ivt (N := n)
      (P := fun k => ¬ HasValence P U (.snoc Q (mixTick tk₀ tk₁ k)) true)
      hM0_not1 (not_not.mpr hMn_has1)
  have hhas1_j1' : HasValence P U (.snoc Q (mixTick tk₀ tk₁ (j + 1))) true :=
    not_not.mp hhas1_j1
  have hnot0_j1 : ¬ HasValence P U (.snoc Q (mixTick tk₀ tk₁ (j + 1))) false := by
    intro h0
    exact hmaxQ (mixTick tk₀ tk₁ (j + 1)) (by simp [mixTick, ht0]) (fun _ => rfl)
      (mixTick_legal hteq hb0 hb1 (j + 1)) ⟨h0, hhas1_j1'⟩
  have hcut := mixTick_cutIndist hf1 hLQ hcardQ ht0 ht1 hb0 hb1 hj
  have hcut_ge : ((f - 1 : ℕ) : ℝ) * U.d ≤ (Trace.snoc Q (mixTick tk₀ tk₁ j)).lastTime := by
    change _ ≤ tk₀.time
    rw [ht0]
    linarith [U.ha]
  exact not_opposite_univalent_of_cutIndist hSolves hfn hcut hcut_ge hnot1_j hnot0_j1

/-- Corollary: no protocol guarantees survivor decisions by any fixed deadline
    `D < ((f : ℝ) - 1) * d + (b / a) * d`. -/
theorem no_strict_deadline_of_bound {n f : ℕ} {S : Type u} {M : Type v}
    (P : LocalProgram n S M) (U : UncertaintyParams)
    (hf1 : 1 ≤ f) (hfn : f < n) (D : ℝ)
    (hD : D < ((f : ℝ) - 1) * U.d + (U.b / U.a) * U.d)
    (hAgree : ∀ (tr : Trace n), LegalTrace P U tr → (crashedSet (tr.config P)).card ≤ f →
      ∀ i j d₁ d₂,
        (tr.config P).alive i = true → (tr.config P).alive j = true →
        ((tr.config P).loc i).latched = some d₁ →
        ((tr.config P).loc j).latched = some d₂ →
        d₁.value = d₂.value)
    (hValid : ∀ (tr : Trace n) (v : Bool),
      LegalTrace P U tr →
      (∀ i, tr.input i = v) →
      (∀ i, (tr.config P).alive i = true) →
      ∀ i d, ((tr.config P).loc i).latched = some d → d.value = v)
    (hTerm : ∀ (tr : Trace n),
      LegalTrace P U tr → (crashedSet (tr.config P)).card ≤ f →
      strictDeadline U f ≤ tr.lastTime →
      ∀ i, (tr.config P).alive i = true →
        ∃ d, ((tr.config P).loc i).latched = some d ∧ d.time ≤ D) :
    False := by
  have hD' : D < strictDeadline U f := by
    rw [strictDeadline_eq_sub U hf1]
    exact hD
  exact no_strict_deadline P U hf1 hfn
    ⟨hAgree, hValid, fun tr hL hc ht i ha => by
      obtain ⟨d, hlat, hle⟩ := hTerm tr hL hc ht i ha
      exact ⟨d, hlat, lt_of_le_of_lt hle hD'⟩⟩

/-- Every packet still queued after a legal tick can be delivered immediately
after that tick, even when the next computation is farther away than the
message deadline. Its send precedes that delivery in event order when the
timestamps coincide. -/
theorem queuedDeliveryWindow {P : LocalProgram n S M} {U : UncertaintyParams} {tr : Trace n}
    (legal : LegalTrace P U tr) (u q : Fin n) (m : QueuedMsg M)
    (queued : m ∈ (tr.config P).queues u q) :
    m.sendTime ≤ tr.lastTime ∧ tr.lastTime < m.sendTime + U.d := by
  refine ⟨legalTrace_queuesBefore legal u q m queued, ?_⟩
  rw [config_queues_eq_old_append_fresh] at queued
  rcases List.mem_append.mp queued with old | fresh
  · have h := legal.lastTickBody.delay_bound u q m old
    simpa only [Trace.lastTick_time] using h
  · rw [freshQueue_sendTime_eq P tr u q fresh]
    linarith [U.hd]

/-- The selected prefix on each wire can be delivered in its listed order at
the preceding tick's time, before the next computation. Taking prefixes
then appending new sends preserves directed FIFO order even across ticks. -/
theorem selectedDeliveryAfterPreviousTick {P : LocalProgram n S M} {U : UncertaintyParams}
    {tr : Trace n} {tk : TickSpec n} (legal : LegalTrace P U (.snoc tr tk))
    (u q : Fin n) (m : QueuedMsg M)
    (selected : m ∈ ((tr.config P).queues u q).take (tk.deliv u q)) :
    m.sendTime ≤ tr.lastTime ∧ tr.lastTime < m.sendTime + U.d ∧ tr.lastTime < tk.time := by
  have ⟨sent, due⟩ := queuedDeliveryWindow legal.1 u q m (mem_of_mem_take selected)
  exact ⟨sent, due, by linarith [legal.2.1, U.ha]⟩

end DistributedAlgorithms.IOA.TimedConsensusUncertainty
