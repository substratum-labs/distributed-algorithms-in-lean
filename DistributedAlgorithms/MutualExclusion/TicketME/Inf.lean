import DistributedAlgorithms.MutualExclusion.Model
import DistributedAlgorithms.IOA.Invariants
import Mathlib.Data.Fintype.Card

/-! Lynch, *Distributed Algorithms* (1996), §10.9.2 and §10.9.4, Lemma 10.45:
the finite `TicketME` read-modify-write mutual exclusion machine (single atomic
`Fin n × Fin n` cell `(next, granted)`, no ghost state), the unbounded `Nat`
reference machine `InfTicketME`, and the reachable-state invariant of
`InfTicketME` (Lemma 10.45). -/
namespace DistributedAlgorithms.MutualExclusion.TicketME

open IOA SharedMemory.LocalReplay

/-! ### Program Counters, Single Atomic Cell, and RMW Operations -/

/-- The seven control states of `TicketME` and `InfTicketME`, matching `QueueME`. -/
inductive PC where
  | rem
  | enter
  | test
  | leaveTry
  | crit
  | reset
  | leaveExit
  deriving DecidableEq

/-- Alignment between process control state and user region. -/
def PC.region : PC → Region
  | .rem       => .remainder
  | .enter     => .trying
  | .test      => .trying
  | .leaveTry  => .trying
  | .crit      => .critical
  | .reset     => .exit
  | .leaveExit => .exit

/-- Control states in which a process holds a ticket (equivalently, is queued). -/
def PC.queued : PC → Bool
  | .test | .leaveTry | .crit | .reset => true
  | .rem | .enter | .leaveExit         => false

/-- Control states in which a process holds the currently granted ticket. -/
def PC.holds : PC → Bool
  | .leaveTry | .crit | .reset         => true
  | .rem | .enter | .test | .leaveExit => false

theorem pc_eq_rem_of_region {p : PC} (h : p.region = .remainder) : p = .rem := by
  cases p <;> simp [PC.region] at h ⊢

theorem pc_eq_crit_of_region {p : PC} (h : p.region = .critical) : p = .crit := by
  cases p <;> simp [PC.region] at h ⊢

theorem pc_trying_cases {p : PC} (h : p.region = .trying) :
    p = .enter ∨ p = .test ∨ p = .leaveTry := by
  cases p <;> simp [PC.region] at h ⊢

theorem pc_exit_cases {p : PC} (h : p.region = .exit) :
    p = .reset ∨ p = .leaveExit := by
  cases p <;> simp [PC.region] at h ⊢

/-- The single atomic shared cell holding `(next, granted)`. -/
inductive SharedVar where
  | cell
  deriving DecidableEq

/-- Atomic read-modify-write operations on the shared ticket cell. -/
inductive RMWOp where
  | enter
  | test
  | reset
  deriving DecidableEq

/-! ### Modulo-`n` Arithmetic Helpers for `n > 0` -/

/-- Canonical `0 : Fin n` for `hn : 0 < n`. -/
def zeroFin {n : Nat} (hn : 0 < n) : Fin n := ⟨0, hn⟩

/-- Modulo-`n` projection `Nat → Fin n` for `hn : 0 < n`. -/
def ofNatFin {n : Nat} (hn : 0 < n) (k : Nat) : Fin n := ⟨k % n, Nat.mod_lt k hn⟩

/-- Increment modulo `n` on `Fin n` for `hn : 0 < n`. -/
def incFin {n : Nat} (hn : 0 < n) (x : Fin n) : Fin n := ⟨(x.val + 1) % n, Nat.mod_lt _ hn⟩

theorem ofNatFin_zero {n : Nat} (hn : 0 < n) : ofNatFin hn 0 = zeroFin hn := by
  apply Fin.ext
  simp [ofNatFin, zeroFin]

theorem incFin_ofNatFin {n : Nat} (hn : 0 < n) (k : Nat) :
    incFin hn (ofNatFin hn k) = ofNatFin hn (k + 1) := by
  apply Fin.ext
  simp [incFin, ofNatFin, Nat.add_mod]

/-- Half-open window injectivity for modulo `n`: if `a ≤ b < a + n`, then
`b % n = a % n` forces `b = a`. -/
theorem eq_of_mod_eq_of_window {a b n : Nat} (hn : 0 < n)
    (hle : a ≤ b) (hlt : b < a + n) (hmod : b % n = a % n) : b = a := by
  have ha := Nat.div_add_mod a n
  have hb := Nat.div_add_mod b n
  have hq1 : a / n ≤ b / n := by
    by_contra h
    have hgt : b / n + 1 ≤ a / n := by omega
    have hmul : n * (b / n + 1) ≤ n * (a / n) := Nat.mul_le_mul_left n hgt
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  have hq2 : b / n ≤ a / n := by
    by_contra h
    have hgt : a / n + 1 ≤ b / n := by omega
    have hmul : n * (a / n + 1) ≤ n * (b / n) := Nat.mul_le_mul_left n hgt
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  have hq : b / n = a / n := le_antisymm hq2 hq1
  rw [hq, hmod] at hb
  omega

theorem ofNatFin_eq_iff_of_window {a b n : Nat} (hn : 0 < n)
    (hle : a ≤ b) (hlt : b < a + n) :
    ofNatFin hn b = ofNatFin hn a ↔ b = a := by
  constructor
  · intro h
    exact eq_of_mod_eq_of_window hn hle hlt (congrArg Fin.val h)
  · intro h
    rw [h]

/-! ### Finite `TicketME` Machine (No Ghost State, Exact `Fin n × Fin n` Cell) -/

/-- Local process state of finite `TicketME`: control state and optional modulo-`n` ticket. -/
@[ext] structure ProcState (n : Nat) where
  pc : PC
  ticket : Option (Fin n)
  deriving DecidableEq

/-- Chapter 9 shared-memory signature for finite `TicketME`. -/
def signature (n : Nat) : Signature n where
  Var := SharedVar
  Value _ := Fin n × Fin n
  Proc _ := ProcState n
  User _ := PUnit
  Port _ _ := PEmpty
  Local _ := PEmpty
  Access _ _ := RMWOp
  Private _ := PEmpty

/-- Port transitions of finite `TicketME` (receptive inputs, separate `grant` / `done` outputs). -/
def portStep {n : Nat} : {d : Direction} →
    (match d with | .input => Request | .output => Reply) →
    ProcState n → ProcState n → Prop
  | .input,  .tryEntry, p, q => q = (if p.pc = .rem then { p with pc := .enter } else p)
  | .input,  .release,  p, q => q = (if p.pc = .crit then { p with pc := .reset } else p)
  | .output, .grant,    p, q => p.pc = .leaveTry ∧ q = { p with pc := .crit }
  | .output, .done,     p, q => p.pc = .leaveExit ∧ q = { p with pc := .rem }

/-- Readiness of the three RMW accesses on the shared `(next, granted)` cell. -/
def accessReady {n : Nat} : RMWOp → ProcState n → Prop
  | .enter, p => p.pc = .enter
  | .test,  p => p.pc = .test
  | .reset, p => p.pc = .reset

/-- Atomic RMW outcomes on `(next, granted) : Fin n × Fin n`:
- `enter`: sets local ticket to `old.1`, increments `next` mod `n`, moves to `leaveTry`
  iff `old.1 = old.2`, else `test`;
- `test`: compares local ticket to `old.2` without writing;
- `reset`: clears local ticket, increments `granted` mod `n`, moves to `leaveExit`. -/
def accessOutcome {n : Nat} (hn : 0 < n) :
    RMWOp → ProcState n → Fin n × Fin n → ProcState n → Fin n × Fin n → Prop
  | .enter, p, old, q, new =>
      p.pc = .enter ∧
      new = (incFin hn old.1, old.2) ∧
      q = ⟨if old.1 = old.2 then .leaveTry else .test, some old.1⟩
  | .test, p, old, q, new =>
      p.pc = .test ∧
      new = old ∧
      q = ⟨if p.ticket = some old.2 then .leaveTry else .test, p.ticket⟩
  | .reset, p, old, q, new =>
      p.pc = .reset ∧
      new = (old.1, incFin hn old.2) ∧
      q = ⟨.leaveExit, none⟩

/-- The finite `TicketME` shared-memory mutual exclusion machine for `n > 0`. -/
def machine (n : Nat) (hn : 0 < n) : Machine (signature n) where
  procStart _ p := p = ⟨.rem, none⟩
  varStart _ v := v = (zeroFin hn, zeroFin hn)
  userStart _ _ := True
  procInit _ := ⟨⟨.rem, none⟩, rfl⟩
  varInit _ := ⟨(zeroFin hn, zeroFin hn), rfl⟩
  userInit _ := ⟨PUnit.unit, trivial⟩
  port := @fun _ d a p q => portStep (d := d) a p q
  localStep := @fun _ a _ _ => nomatch a
  ready := @fun _ _ a p => accessReady a p
  outcome := @fun _ _ a p old q new => accessOutcome hn a p old q new
  accessTotal := @fun _ _ a p hready v => by
    change ProcState n at p
    change Fin n × Fin n at v
    cases a with
    | enter =>
      exact ⟨⟨if v.1 = v.2 then .leaveTry else .test, some v.1⟩,
        (incFin hn v.1, v.2), hready, rfl, rfl⟩
    | test =>
      exact ⟨⟨if p.ticket = some v.2 then .leaveTry else .test, p.ticket⟩,
        v, hready, rfl, rfl⟩
    | reset =>
      exact ⟨⟨.leaveExit, none⟩,
        (v.1, incFin hn v.2), hready, rfl, rfl⟩
  userPort := @fun _ _ _ _ _ => True
  privateStep := @fun _ a _ _ => nomatch a
  procInput := @fun _ a p => by
    change ProcState n at p
    cases a with
    | tryEntry => exact ⟨if p.pc = .rem then { p with pc := .enter } else p, rfl⟩
    | release => exact ⟨if p.pc = .crit then { p with pc := .reset } else p, rfl⟩
  userInput := @fun _ _ _ => ⟨PUnit.unit, trivial⟩

abbrev ClosedRun {n : Nat} (U : Collection (signature n)) :=
  Path (Config U) (Label (signature n))

def pcAt {n : Nat} {U : Collection (signature n)} (s : Config U) (i : Fin n) : PC :=
  (s.1.proc i).pc

def ticketAt {n : Nat} {U : Collection (signature n)} (s : Config U) (i : Fin n) : Option (Fin n) :=
  (s.1.proc i).ticket

def nextAt {n : Nat} {U : Collection (signature n)} (s : Config U) : Fin n :=
  (s.1.heap .cell).1

def grantedAt {n : Nat} {U : Collection (signature n)} (s : Config U) : Fin n :=
  (s.1.heap .cell).2

/-- Process `i` executes its atomic `enter` RMW step at position `k` in finite `TicketME`. -/
def EnqueueAt {n : Nat} {U : Collection (signature n)} (r : ClosedRun U) (k : Nat) (i : Fin n) : Prop :=
  ∃ t, r.events.get? k = some (⟨i, .access .cell .enter⟩, t)

theorem enabled_iff_active {n : Nat} (hn : 0 < n) {U : Collection (signature n)}
    {s : Config U} {i : Fin n} :
    Enabled (machine n hn) U s i ↔ Active (pcAt s i).region := by
  rw [enabled_iff_local]
  constructor
  · rintro ⟨op, hready⟩
    cases op with
    | port d b =>
      cases d with
      | input => exact hready.elim
      | output =>
        rcases hready with ⟨q, hq⟩
        cases b with
        | grant =>
          have hp : pcAt s i = .leaveTry := hq.1
          simp [hp, PC.region, Active]
        | done =>
          have hp : pcAt s i = .leaveExit := hq.1
          simp [hp, PC.region, Active]
    | internal a => exact nomatch a
    | access x a =>
      cases a with
      | enter =>
        have hp : pcAt s i = .enter := hready
        simp [hp, PC.region, Active]
      | test =>
        have hp : pcAt s i = .test := hready
        simp [hp, PC.region, Active]
      | reset =>
        have hp : pcAt s i = .reset := hready
        simp [hp, PC.region, Active]
    | user a => exact hready.elim
  · intro hact
    cases hp : pcAt s i with
    | rem => simp [hp, PC.region, Active] at hact
    | enter => exact ⟨.access .cell .enter, hp⟩
    | test => exact ⟨.access .cell .test, hp⟩
    | leaveTry => exact ⟨.port .output .grant, ⟨{ s.1.proc i with pc := .crit }, hp, rfl⟩⟩
    | crit => simp [hp, PC.region, Active] at hact
    | reset => exact ⟨.access .cell .reset, hp⟩
    | leaveExit => exact ⟨.port .output .done, ⟨{ s.1.proc i with pc := .rem }, hp, rfl⟩⟩

/-! ### Unbounded Reference Machine `InfTicketME` (`Nat × Nat` Cell) -/

/-- Local process state of the unbounded reference machine `InfTicketME`. -/
@[ext] structure InfProc where
  pc : PC
  ticket : Option Nat
  deriving DecidableEq

/-- Chapter 9 shared-memory signature for the unbounded reference machine `InfTicketME`. -/
def infSignature (n : Nat) : Signature n where
  Var := SharedVar
  Value _ := Nat × Nat
  Proc _ := InfProc
  User _ := PUnit
  Port _ _ := PEmpty
  Local _ := PEmpty
  Access _ _ := RMWOp
  Private _ := PEmpty

/-- Port transitions of `InfTicketME`. -/
def infPortStep : {d : Direction} →
    (match d with | .input => Request | .output => Reply) →
    InfProc → InfProc → Prop
  | .input,  .tryEntry, p, q => q = (if p.pc = .rem then { p with pc := .enter } else p)
  | .input,  .release,  p, q => q = (if p.pc = .crit then { p with pc := .reset } else p)
  | .output, .grant,    p, q => p.pc = .leaveTry ∧ q = { p with pc := .crit }
  | .output, .done,     p, q => p.pc = .leaveExit ∧ q = { p with pc := .rem }

/-- RMW readiness of `InfTicketME`. -/
def infAccessReady : RMWOp → InfProc → Prop
  | .enter, p => p.pc = .enter
  | .test,  p => p.pc = .test
  | .reset, p => p.pc = .reset

/-- Atomic RMW outcomes of `InfTicketME` on `(next, granted) : Nat × Nat`. -/
def infAccessOutcome :
    RMWOp → InfProc → Nat × Nat → InfProc → Nat × Nat → Prop
  | .enter, p, old, q, new =>
      p.pc = .enter ∧
      new = (old.1 + 1, old.2) ∧
      q = ⟨if old.1 = old.2 then .leaveTry else .test, some old.1⟩
  | .test, p, old, q, new =>
      p.pc = .test ∧
      new = old ∧
      q = ⟨if p.ticket = some old.2 then .leaveTry else .test, p.ticket⟩
  | .reset, p, old, q, new =>
      p.pc = .reset ∧
      new = (old.1, old.2 + 1) ∧
      q = ⟨.leaveExit, none⟩

/-- The unbounded `InfTicketME` shared-memory machine for `n` processes. -/
def infMachine (n : Nat) : Machine (infSignature n) where
  procStart _ p := p = ⟨.rem, none⟩
  varStart _ v := v = (0, 0)
  userStart _ _ := True
  procInit _ := ⟨⟨.rem, none⟩, rfl⟩
  varInit _ := ⟨(0, 0), rfl⟩
  userInit _ := ⟨PUnit.unit, trivial⟩
  port := @fun _ d a p q => infPortStep (d := d) a p q
  localStep := @fun _ a _ _ => nomatch a
  ready := @fun _ _ a p => infAccessReady a p
  outcome := @fun _ _ a p old q new => infAccessOutcome a p old q new
  accessTotal := @fun _ _ a p hready v => by
    change InfProc at p
    change Nat × Nat at v
    cases a with
    | enter =>
      exact ⟨⟨if v.1 = v.2 then .leaveTry else .test, some v.1⟩,
        (v.1 + 1, v.2), hready, rfl, rfl⟩
    | test =>
      exact ⟨⟨if p.ticket = some v.2 then .leaveTry else .test, p.ticket⟩,
        v, hready, rfl, rfl⟩
    | reset =>
      exact ⟨⟨.leaveExit, none⟩,
        (v.1, v.2 + 1), hready, rfl, rfl⟩
  userPort := @fun _ _ _ _ _ => True
  privateStep := @fun _ a _ _ => nomatch a
  procInput := @fun _ a p => by
    change InfProc at p
    cases a with
    | tryEntry => exact ⟨if p.pc = .rem then { p with pc := .enter } else p, rfl⟩
    | release => exact ⟨if p.pc = .crit then { p with pc := .reset } else p, rfl⟩
  userInput := @fun _ _ _ => ⟨PUnit.unit, trivial⟩

abbrev InfClosedRun {n : Nat} (U : Collection (infSignature n)) :=
  Path (Config U) (Label (infSignature n))

def infPcAt {n : Nat} {U : Collection (infSignature n)} (s : Config U) (i : Fin n) : PC :=
  (s.1.proc i).pc

def infTicketAt {n : Nat} {U : Collection (infSignature n)} (s : Config U) (i : Fin n) : Option Nat :=
  (s.1.proc i).ticket

def infNextAt {n : Nat} {U : Collection (infSignature n)} (s : Config U) : Nat :=
  (s.1.heap .cell).1

def infGrantedAt {n : Nat} {U : Collection (infSignature n)} (s : Config U) : Nat :=
  (s.1.heap .cell).2

/-- Process `i` executes its atomic `enter` RMW step at position `k` in `InfTicketME`. -/
def InfEnqueueAt {n : Nat} {U : Collection (infSignature n)}
    (r : InfClosedRun U) (k : Nat) (i : Fin n) : Prop :=
  ∃ t, r.events.get? k = some (⟨i, .access .cell .enter⟩, t)

theorem inf_enabled_iff_active {n : Nat} {U : Collection (infSignature n)}
    {s : Config U} {i : Fin n} :
    Enabled (infMachine n) U s i ↔ Active (infPcAt s i).region := by
  rw [enabled_iff_local]
  constructor
  · rintro ⟨op, hready⟩
    cases op with
    | port d b =>
      cases d with
      | input => exact hready.elim
      | output =>
        rcases hready with ⟨q, hq⟩
        cases b with
        | grant =>
          have hp : infPcAt s i = .leaveTry := hq.1
          simp [hp, PC.region, Active]
        | done =>
          have hp : infPcAt s i = .leaveExit := hq.1
          simp [hp, PC.region, Active]
    | internal a => exact nomatch a
    | access x a =>
      cases a with
      | enter =>
        have hp : infPcAt s i = .enter := hready
        simp [hp, PC.region, Active]
      | test =>
        have hp : infPcAt s i = .test := hready
        simp [hp, PC.region, Active]
      | reset =>
        have hp : infPcAt s i = .reset := hready
        simp [hp, PC.region, Active]
    | user a => exact hready.elim
  · intro hact
    cases hp : infPcAt s i with
    | rem => simp [hp, PC.region, Active] at hact
    | enter => exact ⟨.access .cell .enter, hp⟩
    | test => exact ⟨.access .cell .test, hp⟩
    | leaveTry => exact ⟨.port .output .grant, ⟨{ s.1.proc i with pc := .crit }, hp, rfl⟩⟩
    | crit => simp [hp, PC.region, Active] at hact
    | reset => exact ⟨.access .cell .reset, hp⟩
    | leaveExit => exact ⟨.port .output .done, ⟨{ s.1.proc i with pc := .rem }, hp, rfl⟩⟩

/-! ### Lemma 10.45: Reachable State Invariant of `InfTicketME` -/

/-- Lynch (1996), §10.9.4, Lemma 10.45 invariant on `InfTicketME` states:
- `regionSync`: every user's region matches its process PC;
- `ticketSomeIff`: a process holds a ticket iff its PC is `test`, `leaveTry`, `crit`, or `reset`;
- `ticketRange` / `ticketInjective` / `ticketSurjective`: unique ticket holders exactly fill `[granted, next)`;
- `bounds`: `granted ≤ next ≤ granted + n`;
- `holdsGranted`: processes in `leaveTry`, `crit`, or `reset` hold `granted`. -/
structure InfInv {n : Nat} {U : Collection (infSignature n)} (s : Config U) : Prop where
  regionSync : ∀ i, regionAt U s i = (infPcAt s i).region
  ticketSomeIff : ∀ i, (infTicketAt s i).isSome ↔ (infPcAt s i).queued = true
  ticketRange : ∀ i t, infTicketAt s i = some t → infGrantedAt s ≤ t ∧ t < infNextAt s
  ticketInjective : ∀ i j t, infTicketAt s i = some t → infTicketAt s j = some t → i = j
  ticketSurjective : ∀ t, infGrantedAt s ≤ t → t < infNextAt s → ∃ i, infTicketAt s i = some t
  bounds : infGrantedAt s ≤ infNextAt s ∧ infNextAt s ≤ infGrantedAt s + n
  holdsGranted : ∀ i, (infPcAt s i).holds = true → infTicketAt s i = some (infGrantedAt s)

theorem infInv_ticket_none_iff {n : Nat} {U : Collection (infSignature n)} {s : Config U}
    (h : InfInv s) (i : Fin n) :
    infTicketAt s i = none ↔ (infPcAt s i).queued = false := by
  cases ht : infTicketAt s i with
  | none =>
    have := h.ticketSomeIff i
    rw [ht] at this
    cases hq : (infPcAt s i).queued <;> simp [hq] at this ⊢
  | some t =>
    have := h.ticketSomeIff i
    rw [ht] at this
    cases hq : (infPcAt s i).queued <;> simp [hq] at this ⊢

theorem infInv_leaveExit_ticket_none {n : Nat} {U : Collection (infSignature n)} {s : Config U}
    (h : InfInv s) {i : Fin n} (hp : infPcAt s i = .leaveExit) :
    infTicketAt s i = none :=
  (infInv_ticket_none_iff h i).mpr (by simp [hp, PC.queued])

theorem infInv_ticket_existsUnique {n : Nat} {U : Collection (infSignature n)} {s : Config U}
    (h : InfInv s) {t : Nat} (hle : infGrantedAt s ≤ t) (hlt : t < infNextAt s) :
    ∃! i : Fin n, infTicketAt s i = some t := by
  obtain ⟨i, hi⟩ := h.ticketSurjective t hle hlt
  exact ⟨i, hi, fun j hj => h.ticketInjective j i t hj hi⟩

/-- Strict pending-count bound for Lemma 10.46's `enter` case: if some process `i`
holds no ticket (e.g. `pc = .enter`), then at most `n - 1` processes hold tickets,
so `next < granted + n`. -/
theorem next_lt_granted_add_n_of_no_ticket {n : Nat} {U : Collection (infSignature n)}
    {s : Config U} (h : InfInv s) {i : Fin n} (hi : infTicketAt s i = none) :
    infNextAt s < infGrantedAt s + n := by
  classical
  let d := infNextAt s - infGrantedAt s
  have hle : infGrantedAt s ≤ infNextAt s := h.bounds.1
  have find (k : Fin (d + 1)) (hk : k.val < d) :
      ∃ j, infTicketAt s j = some (infGrantedAt s + k.val) :=
    h.ticketSurjective _ (Nat.le_add_right _ _) (by omega)
  let f : Fin (d + 1) → Fin n := fun k =>
    if hk : k.val < d then
      (find k hk).choose
    else i
  have hf : Function.Injective f := by
    intro k₁ k₂ heq
    by_cases h₁ : k₁.val < d <;> by_cases h₂ : k₂.val < d
    · have ht₁ : infTicketAt s (f k₁) = some (infGrantedAt s + k₁.val) := by
        simp only [f, dite_eq_left h₁]
        exact (find k₁ h₁).choose_spec
      have ht₂ : infTicketAt s (f k₂) = some (infGrantedAt s + k₂.val) := by
        simp only [f, dite_eq_left h₂]
        exact (find k₂ h₂).choose_spec
      rw [heq] at ht₁
      have hval : infGrantedAt s + k₁.val = infGrantedAt s + k₂.val :=
        Option.some.inj (ht₁.symm.trans ht₂)
      exact Fin.ext (by omega)
    · have ht₁ : infTicketAt s (f k₁) = some (infGrantedAt s + k₁.val) := by
        simp only [f, dite_eq_left h₁]
        exact (find k₁ h₁).choose_spec
      have hfi : f k₂ = i := by simp only [f, dite_eq_right h₂]
      rw [heq, hfi, hi] at ht₁
      cases ht₁
    · have ht₂ : infTicketAt s (f k₂) = some (infGrantedAt s + k₂.val) := by
        simp only [f, dite_eq_left h₂]
        exact (find k₂ h₂).choose_spec
      have hfi : f k₁ = i := by simp only [f, dite_eq_right h₁]
      rw [← heq, hfi, hi] at ht₂
      cases ht₂
    · have := k₁.isLt
      have := k₂.isLt
      exact Fin.ext (by omega)
  have hcard := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin] at hcard
  omega

theorem infInv_enter_next_lt_granted_add_n {n : Nat} {U : Collection (infSignature n)}
    {s : Config U} (h : InfInv s) {i : Fin n} (hp : infPcAt s i = .enter) :
    infNextAt s < infGrantedAt s + n :=
  next_lt_granted_add_n_of_no_ticket h ((infInv_ticket_none_iff h i).mpr (by simp [hp, PC.queued]))

theorem infInv_init {n : Nat} {U : Collection (infSignature n)} {s : Config U}
    (h : (closed (infMachine n) U).initial s) : InfInv s where
  regionSync i := by
    have hp : s.1.proc i = ⟨.rem, none⟩ := h.1.1 i
    simpa [infPcAt, hp, PC.region] using (show regionAt U s i = .remainder from U.remainder (h.2 i))
  ticketSomeIff i := by
    have hp : s.1.proc i = ⟨.rem, none⟩ := h.1.1 i
    simp [infTicketAt, infPcAt, hp, PC.queued]
  ticketRange i t ht := by
    have hp : s.1.proc i = ⟨.rem, none⟩ := h.1.1 i
    simp [infTicketAt, hp] at ht
  ticketInjective i j t hi _ := by
    have hp : s.1.proc i = ⟨.rem, none⟩ := h.1.1 i
    simp [infTicketAt, hp] at hi
  ticketSurjective t hle hlt := by
    have hc : s.1.heap .cell = (0, 0) := h.1.2 .cell
    simp [infNextAt, infGrantedAt, hc] at hlt
  bounds := by
    have hc : s.1.heap .cell = (0, 0) := h.1.2 .cell
    simp [infNextAt, infGrantedAt, hc]
  holdsGranted i hi := by
    have hp : s.1.proc i = ⟨.rem, none⟩ := h.1.1 i
    simp [infPcAt, hp, PC.holds] at hi

set_option allowUnsafeReducibility true in
attribute [local reducible] ports infSignature

theorem infInv_step {n : Nat} {U : Collection (infSignature n)} {s t : Config U}
    {a : Label (infSignature n)} (h : InfInv s)
    (st : (closed (infMachine n) U).step s a t) : InfInv t := by
  rcases a with ⟨i, op⟩
  rcases st with ⟨⟨hpe, hother_proc⟩, hint, hother_user⟩
  cases op with
  | internal e => exact nomatch e
  | user e => exact nomatch e
  | port d b =>
    rcases hpe with ⟨hport, hheap⟩
    cases d with
    | input =>
      cases b with
      | tryEntry =>
        have hsends := U.sends hint
        have hrem : infPcAt s i = .rem :=
          pc_eq_rem_of_region ((h.regionSync i).symm.trans hsends.1)
        have hpi : t.1.proc i = { s.1.proc i with pc := .enter } := by
          change (s.1.proc i).pc = .rem at hrem
          change t.1.proc i = (if (s.1.proc i).pc = .rem then
            { s.1.proc i with pc := .enter } else s.1.proc i) at hport
          rwa [ite_eq_left hrem] at hport
        have htick : ∀ j, infTicketAt t j = infTicketAt s j := by
          intro j
          by_cases hj : j = i
          · subst j; simp [infTicketAt, hpi]
          · simp [infTicketAt, hother_proc j hj]
        have hnxt : infNextAt t = infNextAt s := by simp [infNextAt, hheap]
        have hgr : infGrantedAt t = infGrantedAt s := by simp [infGrantedAt, hheap]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro j
          by_cases hj : j = i
          · subst j; simp [infPcAt, hpi, PC.region, regionAt, hsends.2, Request.target]
          · simpa [regionAt, infPcAt, hother_user j hj, hother_proc j hj] using h.regionSync j
        · intro j
          by_cases hj : j = i
          · subst j
            rw [htick i]
            have oldPc : (s.1.proc i).pc = .rem := hrem
            simpa [infPcAt, hpi, oldPc, PC.queued] using h.ticketSomeIff i
          · simpa [htick j, infPcAt, infTicketAt, hother_proc j hj] using h.ticketSomeIff j
        · intro j v hv
          rw [hnxt, hgr]
          exact h.ticketRange j v (htick j ▸ hv)
        · intro j₁ j₂ v h₁ h₂
          exact h.ticketInjective j₁ j₂ v (htick j₁ ▸ h₁) (htick j₂ ▸ h₂)
        · intro v hle hlt
          rw [hgr] at hle
          rw [hnxt] at hlt
          obtain ⟨j, hj⟩ := h.ticketSurjective v hle hlt
          exact ⟨j, by rw [htick j]; exact hj⟩
        · rw [hnxt, hgr]; exact h.bounds
        · intro j hj
          rw [htick j, hgr]
          by_cases hji : j = i
          · subst j; simp [infPcAt, hpi, PC.holds] at hj
          · apply h.holdsGranted j
            simpa [infPcAt, hother_proc j hji] using hj
      | release =>
        have hsends := U.sends hint
        have hcrit : infPcAt s i = .crit :=
          pc_eq_crit_of_region ((h.regionSync i).symm.trans hsends.1)
        have hpi : t.1.proc i = { s.1.proc i with pc := .reset } := by
          change (s.1.proc i).pc = .crit at hcrit
          change t.1.proc i = (if (s.1.proc i).pc = .crit then
            { s.1.proc i with pc := .reset } else s.1.proc i) at hport
          rwa [ite_eq_left hcrit] at hport
        have htick : ∀ j, infTicketAt t j = infTicketAt s j := by
          intro j
          by_cases hj : j = i
          · subst j; simp [infTicketAt, hpi]
          · simp [infTicketAt, hother_proc j hj]
        have hnxt : infNextAt t = infNextAt s := by simp [infNextAt, hheap]
        have hgr : infGrantedAt t = infGrantedAt s := by simp [infGrantedAt, hheap]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro j
          by_cases hj : j = i
          · subst j; simp [infPcAt, hpi, PC.region, regionAt, hsends.2, Request.target]
          · simpa [regionAt, infPcAt, hother_user j hj, hother_proc j hj] using h.regionSync j
        · intro j
          by_cases hj : j = i
          · subst j
            rw [htick i]
            have oldPc : (s.1.proc i).pc = .crit := hcrit
            simpa [infPcAt, hpi, oldPc, PC.queued] using h.ticketSomeIff i
          · simpa [htick j, infPcAt, infTicketAt, hother_proc j hj] using h.ticketSomeIff j
        · intro j v hv
          rw [hnxt, hgr]
          exact h.ticketRange j v (htick j ▸ hv)
        · intro j₁ j₂ v h₁ h₂
          exact h.ticketInjective j₁ j₂ v (htick j₁ ▸ h₁) (htick j₂ ▸ h₂)
        · intro v hle hlt
          rw [hgr] at hle
          rw [hnxt] at hlt
          obtain ⟨j, hj⟩ := h.ticketSurjective v hle hlt
          exact ⟨j, by rw [htick j]; exact hj⟩
        · rw [hnxt, hgr]; exact h.bounds
        · intro j hj
          rw [htick j, hgr]
          by_cases hji : j = i
          · subst j
            exact h.holdsGranted i (by simp [hcrit, PC.holds])
          · apply h.holdsGranted j
            simpa [infPcAt, hother_proc j hji] using hj
    | output =>
      cases b with
      | grant =>
        have hrec := U.receives hint
        rcases hport with ⟨hlt, hpi⟩
        have htick : ∀ j, infTicketAt t j = infTicketAt s j := by
          intro j
          by_cases hj : j = i
          · subst j; simp [infTicketAt, hpi]
          · simp [infTicketAt, hother_proc j hj]
        have hnxt : infNextAt t = infNextAt s := by simp [infNextAt, hheap]
        have hgr : infGrantedAt t = infGrantedAt s := by simp [infGrantedAt, hheap]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro j
          by_cases hj : j = i
          · subst j; simp [infPcAt, hpi, PC.region, regionAt, hrec, Reply.target]
          · simpa [regionAt, infPcAt, hother_user j hj, hother_proc j hj] using h.regionSync j
        · intro j
          by_cases hj : j = i
          · subst j
            rw [htick i]
            simpa [infPcAt, hpi, hlt, PC.queued] using h.ticketSomeIff i
          · simpa [htick j, infPcAt, infTicketAt, hother_proc j hj] using h.ticketSomeIff j
        · intro j v hv
          rw [hnxt, hgr]
          exact h.ticketRange j v (htick j ▸ hv)
        · intro j₁ j₂ v h₁ h₂
          exact h.ticketInjective j₁ j₂ v (htick j₁ ▸ h₁) (htick j₂ ▸ h₂)
        · intro v hle hlt'
          rw [hgr] at hle
          rw [hnxt] at hlt'
          obtain ⟨j, hj⟩ := h.ticketSurjective v hle hlt'
          exact ⟨j, by rw [htick j]; exact hj⟩
        · rw [hnxt, hgr]; exact h.bounds
        · intro j hj
          rw [htick j, hgr]
          by_cases hji : j = i
          · subst j
            exact h.holdsGranted i (by simp [infPcAt, hlt, PC.holds])
          · apply h.holdsGranted j
            simpa [infPcAt, hother_proc j hji] using hj
      | done =>
        have hrec := U.receives hint
        rcases hport with ⟨hle, hpi⟩
        have htick : ∀ j, infTicketAt t j = infTicketAt s j := by
          intro j
          by_cases hj : j = i
          · subst j; simp [infTicketAt, hpi]
          · simp [infTicketAt, hother_proc j hj]
        have hnxt : infNextAt t = infNextAt s := by simp [infNextAt, hheap]
        have hgr : infGrantedAt t = infGrantedAt s := by simp [infGrantedAt, hheap]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro j
          by_cases hj : j = i
          · subst j; simp [infPcAt, hpi, PC.region, regionAt, hrec, Reply.target]
          · simpa [regionAt, infPcAt, hother_user j hj, hother_proc j hj] using h.regionSync j
        · intro j
          by_cases hj : j = i
          · subst j
            rw [htick i]
            simpa [infPcAt, hpi, hle, PC.queued] using h.ticketSomeIff i
          · simpa [htick j, infPcAt, infTicketAt, hother_proc j hj] using h.ticketSomeIff j
        · intro j v hv
          rw [hnxt, hgr]
          exact h.ticketRange j v (htick j ▸ hv)
        · intro j₁ j₂ v h₁ h₂
          exact h.ticketInjective j₁ j₂ v (htick j₁ ▸ h₁) (htick j₂ ▸ h₂)
        · intro v hle' hlt'
          rw [hgr] at hle'
          rw [hnxt] at hlt'
          obtain ⟨j, hj⟩ := h.ticketSurjective v hle' hlt'
          exact ⟨j, by rw [htick j]; exact hj⟩
        · rw [hnxt, hgr]; exact h.bounds
        · intro j hj
          rw [htick j, hgr]
          by_cases hji : j = i
          · subst j; simp [infPcAt, hpi, PC.holds] at hj
          · apply h.holdsGranted j
            simpa [infPcAt, hother_proc j hji] using hj
  | access x rmw =>
    cases x
    rcases hpe with ⟨_, hout, _⟩
    have huser : ∀ j, t.2 j = s.2 j := fun j =>
      if hj : j = i then hj ▸ hint else hother_user j hj
    cases rmw with
    | enter =>
      rcases hout with ⟨hp_enter, hcell, hpi⟩
      have hi_none : infTicketAt s i = none :=
        (infInv_ticket_none_iff h i).mpr (by simp [infPcAt, hp_enter, PC.queued])
      have hstrict : infNextAt s < infGrantedAt s + n :=
        next_lt_granted_add_n_of_no_ticket h hi_none
      have hnxt : infNextAt t = infNextAt s + 1 := by simp [infNextAt, hcell]
      have hgr : infGrantedAt t = infGrantedAt s := by simp [infGrantedAt, hcell]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j
        by_cases hj : j = i
        · subst j
          have hreg := h.regionSync i
          rw [regionAt, huser i]
          change regionAt U s i = _
          rw [hreg]
          simp only [infPcAt, hp_enter, hpi]
          split_ifs <;> rfl
        · simpa [regionAt, huser j, infPcAt, hother_proc j hj] using h.regionSync j
      · intro j
        by_cases hj : j = i
        · subst j
          simp only [infTicketAt, infPcAt, hpi]
          split_ifs <;> simp [PC.queued]
        · simpa [infTicketAt, infPcAt, infTicketAt, hother_proc j hj] using h.ticketSomeIff j
      · intro j v hv
        rw [hnxt, hgr]
        by_cases hj : j = i
        · subst j
          simp only [infTicketAt, hpi] at hv
          cases hv
          exact ⟨h.bounds.1, Nat.lt_succ_self _⟩
        · have hv' : infTicketAt s j = some v := by simpa [infTicketAt, hother_proc j hj] using hv
          have hr := h.ticketRange j v hv'
          exact ⟨hr.1, Nat.lt_succ_of_lt hr.2⟩
      · intro j₁ j₂ v h₁ h₂
        by_cases hj₁ : j₁ = i <;> by_cases hj₂ : j₂ = i
        · rw [hj₁, hj₂]
        · subst j₁
          simp only [infTicketAt, hpi] at h₁
          cases h₁
          have h₂' : infTicketAt s j₂ = some (infNextAt s) := by
            simpa [infTicketAt, infNextAt, hother_proc j₂ hj₂] using h₂
          have hlt := (h.ticketRange j₂ _ h₂').2
          exact False.elim (Nat.lt_irrefl _ hlt)
        · subst j₂
          simp only [infTicketAt, hpi] at h₂
          cases h₂
          have h₁' : infTicketAt s j₁ = some (infNextAt s) := by
            simpa [infTicketAt, infNextAt, hother_proc j₁ hj₁] using h₁
          have hlt := (h.ticketRange j₁ _ h₁').2
          exact False.elim (Nat.lt_irrefl _ hlt)
        · exact h.ticketInjective j₁ j₂ v
            (by simpa [infTicketAt, infNextAt, hother_proc j₁ hj₁] using h₁)
            (by simpa [infTicketAt, infNextAt, hother_proc j₂ hj₂] using h₂)
      · intro v hle hlt
        rw [hgr] at hle
        rw [hnxt] at hlt
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hlt' | rfl
        · obtain ⟨j, hj⟩ := h.ticketSurjective v hle hlt'
          have hji : j ≠ i := fun heq => by rw [heq, hi_none] at hj; cases hj
          exact ⟨j, by simpa [infTicketAt, hother_proc j hji] using hj⟩
        · exact ⟨i, by simp [infTicketAt, hpi, infNextAt]⟩
      · rw [hnxt, hgr]
        exact ⟨Nat.le_succ_of_le h.bounds.1, hstrict⟩
      · intro j hj
        rw [hgr]
        by_cases hji : j = i
        · subst j
          simp only [infPcAt, hpi] at hj
          split_ifs at hj with heq
          · simp [infTicketAt, hpi, infNextAt, infGrantedAt, heq]
          · simp [PC.holds] at hj
        · rw [infTicketAt, hother_proc j hji]
          exact h.holdsGranted j (by simpa [infPcAt, hother_proc j hji] using hj)
    | test =>
      rcases hout with ⟨hp_test, hcell, hpi⟩
      have htick : ∀ j, infTicketAt t j = infTicketAt s j := by
        intro j
        by_cases hj : j = i
        · subst j; simp [infTicketAt, hpi]
        · simp [infTicketAt, hother_proc j hj]
      have hnxt : infNextAt t = infNextAt s := by simp [infNextAt, hcell]
      have hgr : infGrantedAt t = infGrantedAt s := by simp [infGrantedAt, hcell]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j
        by_cases hj : j = i
        · subst j
          have hreg := h.regionSync i
          rw [regionAt, huser i]
          change regionAt U s i = _
          rw [hreg]
          simp only [infPcAt, hp_test, hpi]
          split_ifs <;> rfl
        · simpa [regionAt, huser j, infPcAt, hother_proc j hj] using h.regionSync j
      · intro j
        by_cases hj : j = i
        · subst j
          rw [htick i]
          have hiff := h.ticketSomeIff i
          simp only [infPcAt, hp_test, PC.queued] at hiff
          simp only [infPcAt, hpi]
          split_ifs <;> simpa [PC.queued] using hiff
        · simpa [htick j, infPcAt, infTicketAt, hother_proc j hj] using h.ticketSomeIff j
      · intro j v hv
        rw [hnxt, hgr]
        exact h.ticketRange j v (htick j ▸ hv)
      · intro j₁ j₂ v h₁ h₂
        exact h.ticketInjective j₁ j₂ v (htick j₁ ▸ h₁) (htick j₂ ▸ h₂)
      · intro v hle hlt
        rw [hgr] at hle
        rw [hnxt] at hlt
        obtain ⟨j, hj⟩ := h.ticketSurjective v hle hlt
        exact ⟨j, by rw [htick j]; exact hj⟩
      · rw [hnxt, hgr]; exact h.bounds
      · intro j hj
        rw [htick j, hgr]
        by_cases hji : j = i
        · subst j
          simp only [infPcAt, hpi] at hj
          split_ifs at hj with heq
          · exact heq
          · simp [PC.holds] at hj
        · exact h.holdsGranted j (by simpa [infPcAt, hother_proc j hji] using hj)
    | reset =>
      rcases hout with ⟨hp_reset, hcell, hpi⟩
      have hi_gr : infTicketAt s i = some (infGrantedAt s) :=
        h.holdsGranted i (by simp [infPcAt, hp_reset, PC.holds])
      have hgr_lt : infGrantedAt s < infNextAt s :=
        (h.ticketRange i _ hi_gr).2
      have hnxt : infNextAt t = infNextAt s := by simp [infNextAt, hcell]
      have hgr : infGrantedAt t = infGrantedAt s + 1 := by simp [infGrantedAt, hcell]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j
        by_cases hj : j = i
        · subst j
          have hreg := h.regionSync i
          rw [regionAt, huser i]
          change regionAt U s i = _
          rw [hreg]
          simp only [infPcAt, hp_reset, hpi]
          rfl
        · simpa [regionAt, huser j, infPcAt, hother_proc j hj] using h.regionSync j
      · intro j
        by_cases hj : j = i
        · subst j; simp [infTicketAt, infPcAt, hpi, PC.queued]
        · simpa [infTicketAt, infPcAt, infTicketAt, hother_proc j hj] using h.ticketSomeIff j
      · intro j v hv
        rw [hnxt, hgr]
        by_cases hj : j = i
        · subst j; simp [infTicketAt, hpi] at hv
        · have hv' : infTicketAt s j = some v := by simpa [infTicketAt, hother_proc j hj] using hv
          have hr := h.ticketRange j v hv'
          have hne : v ≠ infGrantedAt s := fun heq =>
            hj (h.ticketInjective j i (infGrantedAt s) (heq ▸ hv') hi_gr)
          exact ⟨by omega, hr.2⟩
      · intro j₁ j₂ v h₁ h₂
        by_cases hj₁ : j₁ = i
        · subst j₁; simp [infTicketAt, hpi] at h₁
        · by_cases hj₂ : j₂ = i
          · subst j₂; simp [infTicketAt, hpi] at h₂
          · exact h.ticketInjective j₁ j₂ v
              (by simpa [infTicketAt, infNextAt, hother_proc j₁ hj₁] using h₁)
              (by simpa [infTicketAt, infNextAt, hother_proc j₂ hj₂] using h₂)
      · intro v hle hlt
        rw [hgr] at hle
        rw [hnxt] at hlt
        obtain ⟨j, hj⟩ := h.ticketSurjective v (Nat.le_of_succ_le hle) hlt
        have hji : j ≠ i := fun heq => by
          rw [heq, hi_gr] at hj
          have := Option.some.inj hj
          omega
        exact ⟨j, by simpa [infTicketAt, hother_proc j hji] using hj⟩
      · rw [hnxt, hgr]
        have := h.bounds.2
        omega
      · intro j hj
        by_cases hji : j = i
        · subst j; simp [infPcAt, hpi, PC.holds] at hj
        · have hj_holds : (infPcAt s j).holds = true := by
            simpa [infPcAt, hother_proc j hji] using hj
          have hj_gr : infTicketAt s j = some (infGrantedAt s) := h.holdsGranted j hj_holds
          exact False.elim (hji (h.ticketInjective j i _ hj_gr hi_gr))

/-- Lynch (1996), §10.9.4, Lemma 10.45: every reachable state of `InfTicketME`
satisfies `InfInv`. -/
theorem lemma_10_45 {n : Nat} {U : Collection (infSignature n)} {s : Config U}
    (reach : Reachable (infMachine n) U s) : InfInv s :=
  Automaton.isInvariant_of_step (fun _ h => infInv_init h) (fun _ hs st => infInv_step hs st) s reach

theorem infPath_inv {n : Nat} {U : Collection (infSignature n)} {r : InfClosedRun U}
    (run : r.IsExecution (closed (infMachine n) U)) (k : Nat) : InfInv (r.stateAt k) :=
  lemma_10_45 (run.reachable_at k)

end DistributedAlgorithms.MutualExclusion.TicketME
