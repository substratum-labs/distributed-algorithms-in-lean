import DistributedAlgorithms.SharedMemory.LocalReplay
import DistributedAlgorithms.IOA.ProbabilisticExecution
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! Lynch §9.7, p. 251. Specialize §8.8 to the open §9.1 algorithm.
Each transition chooses one primitive law before sampling the updated coordinates. -/
namespace DistributedAlgorithms.SharedMemory.Probabilistic

open IOA LocalReplay

variable {n : Nat} {M : Signature n}

/-- Primitive laws of the open algorithm. At a ready record, each old cell
value has its own nonempty set of joint laws. -/
structure Rules (M : Signature n) where
  procStart : (i : Fin n) → M.Proc i → Prop
  varStart : (x : M.Var) → M.Value x → Prop
  procInit : ∀ i, ∃ p, procStart i p
  varInit : ∀ x, ∃ v, varStart x v
  port : {i : Fin n} → {d : Direction} → M.Port i d → M.Proc i → Set (PMF (M.Proc i))
  localStep : {i : Fin n} → M.Local i → M.Proc i → Set (PMF (M.Proc i))
  procInput : ∀ {i} (a : M.Port i .input) p, (port a p).Nonempty
  ready : {i : Fin n} → {x : M.Var} → M.Access i x → M.Proc i → Prop
  access : {i : Fin n} → {x : M.Var} → M.Access i x → M.Proc i → M.Value x →
    Set (PMF (M.Proc i × M.Value x))
  access_enabled : ∀ {i x} (a : M.Access i x) p v, (access a p v).Nonempty ↔ ready a p

/-- Ordinary user endpoints for the optional closed product. -/
structure UserRules (M : Signature n) where
  userStart : (i : Fin n) → M.User i → Prop
  userInit : ∀ i, ∃ u, userStart i u
  userPort : {i : Fin n} → {d : Direction} → M.Port i d → M.User i → M.User i → Prop
  privateStep : {i : Fin n} → M.Private i → M.User i → M.User i → Prop
  userInput : ∀ {i} (a : M.Port i .output) u, ∃ v, userPort a u v

variable (R : Rules M) (U : UserRules M)

/-- Take the union of supports separately for each action and prestate.
The §9.1 interface also carries the ordinary user rules for composition. -/
def supportRules : LocalReplay.Rules M where
  procStart := R.procStart
  varStart := R.varStart
  procInit := R.procInit
  varInit := R.varInit
  port a p q := ∃ ν ∈ R.port a p, q ∈ ν.support
  localStep a p q := ∃ ν ∈ R.localStep a p, q ∈ ν.support
  procInput a p := by
    obtain ⟨ν, hν⟩ := R.procInput a p
    obtain ⟨q, hq⟩ := ν.support_nonempty
    exact ⟨q, ν, hν, hq⟩
  ready := R.ready
  outcome a p v q w := ∃ ν ∈ R.access a p v, (q,w) ∈ ν.support
  accessTotal a p ready v := by
    obtain ⟨ν, hν⟩ := (R.access_enabled a p v).2 ready
    obtain ⟨⟨q,w⟩, h⟩ := ν.support_nonempty
    exact ⟨q, w, ν, hν, h⟩
  userStart := U.userStart
  userInit := U.userInit
  userPort := U.userPort
  privateStep := U.privateStep
  userInput := U.userInput

def installProc (s : SystemState M) (i : Fin n) (q : M.Proc i) : SystemState M :=
  ⟨Function.update s.proc i q, s.heap⟩

noncomputable def install (s : SystemState M) (i : Fin n) (x : M.Var)
    (z : M.Proc i × M.Value x) : SystemState M := by
  classical
  exact ⟨Function.update s.proc i z.1, Function.update s.heap x z.2⟩

/-- Choose one offered law and push it through the coordinate update. -/
def lifted {α S : Type} (laws : Set (PMF α)) (update : α → S) (μ : PMF S) : Prop :=
  ∃ ν ∈ laws, μ = ν.map update

private theorem lifted_support {α S : Type} (laws : Set (PMF α)) (update : α → S) (t : S) :
    (∃ μ, lifted laws update μ ∧ t ∈ μ.support) ↔
      ∃ q, (∃ ν ∈ laws, q ∈ ν.support) ∧ update q = t := by
  constructor
  · rintro ⟨_, ⟨ν, hν, rfl⟩, ht⟩
    obtain ⟨q, hq, eq⟩ := (PMF.mem_support_map_iff ..).mp ht
    exact ⟨q, ⟨ν, hν, hq⟩, eq⟩
  · rintro ⟨q, ⟨ν, hν, hq⟩, rfl⟩
    exact ⟨_, ⟨ν, hν, rfl⟩, (PMF.mem_support_map_iff ..).mpr ⟨q, hq, rfl⟩⟩

theorem proc_support_iff (s t : SystemState M) (i : Fin n) (laws : Set (PMF (M.Proc i))) :
    (∃ μ, lifted laws (installProc s i) μ ∧ t ∈ μ.support) ↔
      ((∃ ν ∈ laws, t.proc i ∈ ν.support) ∧ t.heap = s.heap) ∧
        ∀ j, j ≠ i → t.proc j = s.proc j := by
  rw [lifted_support]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨⟨by simpa [installProc] using hq, rfl⟩, fun _ ne => Function.update_of_ne ne ..⟩
  · rintro ⟨⟨hq, heap⟩, proc⟩
    refine ⟨_, hq, SystemState.ext ?_ heap.symm⟩
    funext j
    by_cases eq : j = i
    · subst j; exact Function.update_self ..
    · exact (Function.update_of_ne eq ..).trans (proc j eq).symm

theorem access_support_iff (s t : SystemState M) {i x} (a : M.Access i x) :
    (∃ μ, lifted (R.access a (s.proc i) (s.heap x)) (install s i x) μ ∧ t ∈ μ.support) ↔
      systemEffect (supportRules R U) s ⟨i,.access x a⟩ t := by
  classical
  rw [lifted_support]
  constructor
  · rintro ⟨⟨q,w⟩, ⟨ν, hν, h⟩, rfl⟩
    refine ⟨⟨(R.access_enabled a _ _).1 ⟨ν, hν⟩, ⟨ν, hν, ?_⟩,
      fun _ ne => Function.update_of_ne ne ..⟩, fun _ ne => Function.update_of_ne ne ..⟩
    simpa [install] using h
  · rintro ⟨⟨_, h, heap⟩, proc⟩
    refine ⟨(t.proc i,t.heap x), h, ?_⟩
    apply SystemState.ext <;> funext j
    · by_cases eq : j = i
      · subst j; exact Function.update_self ..
      · exact (Function.update_of_ne eq ..).trans (proc j eq).symm
    · by_cases eq : j = x
      · subst j; exact Function.update_self ..
      · exact (Function.update_of_ne eq ..).trans (heap j eq).symm

/-- The open probabilistic IOA. User-private labels are absent. -/
noncomputable def algorithm : ProbAutomaton (SystemState M) (Action M) where
  role := systemRole
  initial s := (∀ i, R.procStart i (s.proc i)) ∧ ∀ x, R.varStart x (s.heap x)
  initialized := by
    obtain ⟨p, hp⟩ := Classical.skolem.mp R.procInit
    obtain ⟨h, hh⟩ := Classical.skolem.mp R.varInit
    exact ⟨⟨p,h⟩, hp, hh⟩
  transition s a μ := match a with
    | ⟨i,.port _ b⟩ => lifted (R.port b (s.proc i)) (installProc s i) μ
    | ⟨i,.internal b⟩ => lifted (R.localStep b (s.proc i)) (installProc s i) μ
    | ⟨i,.access x b⟩ => lifted (R.access b (s.proc i) (s.heap x)) (install s i x) μ
    | ⟨_,.user _⟩ => False
  labeled := by
    rintro s ⟨i, op⟩ μ h
    cases op with
    | port d b => cases d <;> intro eq <;> cases eq
    | user b => exact h.elim
    | _ => intro eq; cases eq
  input_enabled := by
    rintro s ⟨i, op⟩ h
    cases op with
    | port d a =>
      cases d with
      | input =>
        obtain ⟨ν, hν⟩ := R.procInput a (s.proc i)
        exact ⟨_, ν, hν, rfl⟩
      | output => cases h
    | _ => cases h

theorem access_enabled_iff (s : SystemState M) {i x} (a : M.Access i x) :
    (∃ μ, (algorithm R).transition s ⟨i,.access x a⟩ μ) ↔ R.ready a (s.proc i) := by
  rw [← R.access_enabled a _ (s.heap x)]
  exact ⟨fun ⟨_, ν, hν, _⟩ => ⟨ν, hν⟩, fun ⟨ν, hν⟩ => ⟨_, ν, hν, rfl⟩⟩

theorem algorithm_step_iff (s t : SystemState M) (a : Action M) :
    (algorithm R).ordinary.step s a t ↔ (LocalReplay.system (supportRules R U)).step s a t := by
  obtain ⟨i, op⟩ := a
  cases op with
  | port d b =>
    have present : systemRole ⟨i,.port d b⟩ ≠ .absent := by cases d <;> intro eq <;> cases eq
    exact (proc_support_iff s t i _).trans (and_iff_right present).symm
  | internal b => exact (proc_support_iff s t i _).trans (and_iff_right (by intro eq; cases eq)).symm
  | access x b => exact (access_support_iff R U s t b).trans (and_iff_right (by intro eq; cases eq)).symm
  | user b => exact ⟨fun ⟨_, h, _⟩ => False.elim h, fun h => False.elim (h.1 rfl)⟩

theorem algorithm_resolution {σ : (algorithm R).Scheduler} {r} (hr : σ.Resolves r) :
    r.IsExecution (LocalReplay.system (supportRules R U)) :=
  ⟨hr.isExecution.1, fun k a t hit => (algorithm_step_iff R U _ _ _).mp (hr.isExecution.2 k a t hit)⟩

theorem algorithm_sampled_frame {σ : (algorithm R).Scheduler} {r} (hr : σ.Resolves r)
    {k i} {op : Op M i} {t} (hit : r.events.get? k = some (⟨i,op⟩,t)) :
    (∀ j, j ≠ i → t.proc j = (r.stateAt k).proc j) ∧
    ∀ y, touched op ≠ some y → t.heap y = (r.stateAt k).heap y := by
  classical
  obtain ⟨μ, law, ht⟩ := hr.isExecution.2 k _ _ hit
  cases op with
  | port d b | internal b =>
    have effect := (proc_support_iff _ t i _).1 ⟨μ, law, ht⟩
    exact ⟨effect.2, fun y _ => congrFun effect.1.2 y⟩
  | access x b =>
    obtain ⟨ν, _, rfl⟩ := law
    obtain ⟨z, _, rfl⟩ := (PMF.mem_support_map_iff ..).1 ht
    exact ⟨fun _ ne => Function.update_of_ne ne ..,
      fun _ other => Function.update_of_ne (fun eq => other (congrArg some eq.symm)) ..⟩
  | user b => exact law.elim

/-- Close with ordinary users. A synchronized choice fixes the user's response
before sampling the algorithm law. A user-private step alone is a point mass. -/
noncomputable def withUsers : ProbAutomaton (State M) (Action M) where
  role := (LocalReplay.closed (supportRules R U)).role
  initial := (LocalReplay.closed (supportRules R U)).initial
  initialized := (LocalReplay.closed (supportRules R U)).initialized
  transition s a μ := if systemRole a = .absent then
    (ProbAutomaton.pointMass (LocalReplay.closed (supportRules R U))).transition s a μ
    else ∃ ν, (algorithm R).transition s.1 a ν ∧ ∃ us, usersEffect (supportRules R U) s.2 a us ∧
      μ = ν.map (fun t => (t,us))
  labeled := by
    rintro s ⟨i, op⟩ μ h
    cases op with
    | port d b => cases d <;> intro eq <;> cases eq
    | _ => intro eq; cases eq
  input_enabled := by
    rintro s ⟨i, op⟩ h
    cases op with
    | port d b => cases d <;> cases h
    | _ => cases h

theorem closed_step_iff (s t : State M) (a : Action M) :
    (withUsers R U).ordinary.step s a t ↔ (LocalReplay.closed (supportRules R U)).step s a t := by
  by_cases absent : systemRole a = .absent
  · simpa only [ProbAutomaton.ordinary, withUsers, ↓reduceIte, absent] using
      ProbAutomaton.pointMass_step (LocalReplay.closed (supportRules R U)) s a t
  · simp only [ProbAutomaton.ordinary, withUsers, ↓reduceIte, absent, LocalReplay.closed_step_iff]
    constructor
    · rintro ⟨_, ⟨ν, law, us, user, rfl⟩, hit⟩
      obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).mp hit
      exact ⟨((algorithm_step_iff R U ..).1 ⟨ν, law, hv⟩).2, user⟩
    · rintro ⟨sys, user⟩
      obtain ⟨ν, law, hv⟩ := (algorithm_step_iff R U ..).2 ⟨absent, sys⟩
      exact ⟨_, ⟨ν, law, t.2, user, rfl⟩, (PMF.mem_support_map_iff ..).2 ⟨t.1, hv, rfl⟩⟩

open ProbAutomaton in
theorem resolution_execution {σ : Scheduler (withUsers R U)} {r} (hr : σ.Resolves r) :
    r.IsExecution (LocalReplay.closed (supportRules R U)) :=
  ⟨hr.isExecution.1, fun k a t hit => (closed_step_iff R U _ _ _).mp (hr.isExecution.2 k a t hit)⟩

/-- Inspect the actual event at boundary k. For a non-access action every
cell is framed. An access also leaves the acting process's user unchanged. -/
theorem sampled_frame {σ : (withUsers R U).Scheduler} {r} (hr : σ.Resolves r)
    {k i} {op : Op M i} {t} (hit : r.events.get? k = some (⟨i,op⟩,t)) :
    (∀ j, j ≠ i → t.1.proc j = (r.stateAt k).1.proc j ∧ t.2 j = (r.stateAt k).2 j) ∧
    (∀ y, touched op ≠ some y → t.1.heap y = (r.stateAt k).1.heap y) ∧
    (systemRole ⟨i,op⟩ = .internal → t.2 = (r.stateAt k).2) := by
  have step := (resolution_execution R U hr).2 k _ _ hit
  exact ⟨fun _ ne => other_actor_frame step ne, fun _ ne => heap_frame step ne,
    fun h => internal_users_stutter h step⟩

namespace Example

open ProbAutomaton

/-- Two processes, two Boolean cells, and a user bit at each process. -/
abbrev sig : Signature 2 where
  Var := Bool
  Value _ := Bool
  Proc _ := Bool
  User _ := Bool
  Port _ _ := Unit
  Local _ := Unit
  Access _ _ := Unit
  Private _ := Unit

noncomputable def coin : PMF Bool :=
  PMF.ofFintype (fun _ => 1 / 2) (by rw [Fintype.sum_bool]; exact ENNReal.add_halves 1)

noncomputable def rules : Rules sig where
  procStart _ p := p = false
  varStart x v := v = x
  procInit _ := ⟨_, rfl⟩
  varInit _ := ⟨_, rfl⟩
  port _ _ := {coin}
  localStep _ _ := {coin}
  procInput _ _ := ⟨coin, rfl⟩
  ready _ p := p = false
  access _ p _ := {ν | p = false ∧ ν = coin.map (fun b => (true,b))}
  access_enabled _ _ _ := ⟨fun ⟨_, hp, _⟩ => hp, fun hp => ⟨_, hp, rfl⟩⟩

def users : UserRules sig where
  userStart _ u := u = true
  userInit _ := ⟨_, rfl⟩
  userPort _ u v := v = u
  privateStep _ u v := v = u
  userInput _ _ := ⟨_, rfl⟩

def start : State sig := (⟨fun _ => false, id⟩, fun _ => true)
def access : Action sig := ⟨0,.access false ()⟩
noncomputable def post (b : Bool) : State sig := (install start.1 0 false (true,b), start.2)

noncomputable def choice (s : State sig) (ready : s.1.proc 0 = false) :
    Choice (withUsers rules users) s :=
  ⟨access, _, _, ⟨_, ⟨ready, rfl⟩, rfl⟩, s.2, ⟨rfl, fun _ _ => rfl⟩, rfl⟩

/-- At a fresh ready record select one access; after observing the result stop. -/
noncomputable def scheduler : Scheduler (withUsers rules users) where
  start := start
  initial := ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun _ => rfl⟩
  choose
    | .start s => if h : s.1.proc 0 = false then some (choice s h) else none
    | .snoc .. => none

theorem selected : scheduler.choose (.start start) = some (choice start rfl) := by
  rfl

theorem post_frame (b : Bool) :
    (post b).1.heap false = b ∧ (post b).1.proc 0 = true ∧
    (post b).1.heap true = start.1.heap true ∧ (post b).1.proc 1 = start.1.proc 1 ∧
    (post b).2 = start.2 := by
  simp [post, install, sig]

/-- The scheduler's first law is the image of the fair bit under the full state update. -/
theorem chosen_law : (choice start rfl).law = coin.map post := by
  change ((coin.map (fun v => (true,v))).map (install start.1 0 false)).map
    (fun t => (t,start.2)) = _
  rw [PMF.map_comp, PMF.map_comp]
  rfl

theorem successor_iff (t : State sig) :
    t ∈ (choice start rfl).law.support ↔ t = post false ∨ t = post true := by
  rw [chosen_law, PMF.mem_support_map_iff]
  constructor
  · rintro ⟨b, _, rfl⟩
    cases b <;> simp
  · rintro (rfl | rfl)
    · exact ⟨false, by change (1 / 2 : ENNReal) ≠ 0; simp, rfl⟩
    · exact ⟨true, by change (1 / 2 : ENNReal) ≠ 0; simp, rfl⟩

private theorem coin_image_mass {S : Type} (f : Bool → S) (inj : Function.Injective f)
    (b : Bool) : (coin.map f) (f b) = 1 / 2 := by
  classical
  rw [PMF.map_apply, tsum_eq_single b]
  · simp [coin]
  · intro a ne
    exact ite_eq_right (fun h => ne (inj h).symm)

/-- At the open initial state the same two-outcome law is offered for an
internal step and each port direction. Only process 0 receives the bit. -/
theorem variable_free_coin :
    ∃ μ, (algorithm rules).transition start.1 ⟨0,.internal ()⟩ μ ∧
      (∀ d, (algorithm rules).transition start.1 ⟨0,.port d ()⟩ μ) ∧
      ∀ b : Bool, μ (installProc start.1 0 b) = 1 / 2 ∧
        (installProc start.1 0 b).proc 0 = b ∧
        (installProc start.1 0 b).proc 1 = start.1.proc 1 ∧
        (installProc start.1 0 b).heap = start.1.heap := by
  refine ⟨coin.map (installProc start.1 0), ⟨coin, rfl, rfl⟩, fun d => ⟨coin, rfl, rfl⟩, ?_⟩
  have inj : Function.Injective (installProc start.1 0) := by
    intro x y h
    simpa [installProc] using congrArg (fun s : SystemState sig => s.proc 0) h
  intro b
  exact ⟨coin_image_mass _ inj b, by simp [installProc], by simp [installProc], rfl⟩

/-- Mass of a complete successor state under the one choice at the initial history. -/
theorem one_step_mass (b : Bool) : (choice start rfl).law (post b) = 1 / 2 := by
  rw [chosen_law]
  apply coin_image_mass
  intro a b eq
  exact (post_frame a).1.symm.trans ((congrArg (fun s : State sig => s.1.heap false) eq).trans
    (post_frame b).1)

noncomputable def run (b : Bool) := Path.ofList start [(access, post b)]

theorem resolves (b : Bool) : scheduler.Resolves (run b) := by
  have ended (k : Nat) : (run b).events.get? (k+1) = none := by simp [run, Path.ofList, Word.ofList]
  have past (k : Nat) : history (run b) (k+1) = .snoc (.start start) access (post b) := by
    induction k with
    | zero => rfl
    | succ k ih => simpa only [history, ended] using ih
  refine ⟨rfl, ?_⟩
  intro k
  cases k with
  | zero =>
    change Scheduler.Outcome (scheduler.choose (.start start)) (some (access,post b))
    rw [selected]
    apply Scheduler.Outcome.sample
    simp [PMF.mem_support_iff, one_step_mass]
  | succ k =>
    rw [past, ended]
    exact .stop

theorem initialized_access (b : Bool) :
    InitialExecution (LocalReplay.closed (supportRules rules users)) start [access] (post b) := by
  have legal := resolution_execution rules users (resolves b)
  exact ⟨legal.1, .cons (legal.2 0 access (post b) rfl) (.nil _)⟩

end Example
end DistributedAlgorithms.SharedMemory.Probabilistic
