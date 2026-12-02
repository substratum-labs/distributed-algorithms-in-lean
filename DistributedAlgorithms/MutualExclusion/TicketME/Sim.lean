import DistributedAlgorithms.MutualExclusion.TicketME.Inf
import DistributedAlgorithms.MutualExclusion.QueueME

/-! Lynch, *Distributed Algorithms* (1996), §10.9.4, Lemma 10.46 and ghost-queue
refinement to `QueueME`:
- Retyping arbitrary cyclic user collections across `TicketME`, `InfTicketME`,
  and `QueueME` (all have `Private _ := PEmpty`).
- Lemma 10.46 (`SimRel`): exact 1-for-1 lockstep bisimulation between reachable
  `InfTicketME` states and finite `TicketME` states, with modulo-`n` projections
  of `(next, granted)` and `Option.map` of local tickets, matching enabledness,
  and finite/infinite `Path` conversions preserving state indices, regions,
  grant/done positions, enqueue positions, and `ProcessFair`.
- Deterministic ghost-queue refinement (`toQueueConfig`) from `InfTicketME` to
  `QueueME`, preserving `Path.IsExecution`, regions, outputs, enqueues,
  `TryingStep`, `bypasses`, `ProcessFair`, and `Reachable`. -/
namespace DistributedAlgorithms.MutualExclusion.TicketME

open IOA SharedMemory.LocalReplay

set_option allowUnsafeReducibility true in
attribute [local reducible] ports signature infSignature QueueME.signature

/-! ### Collection Retyping and Explicit Label Maps -/

/-- Retype any user collection from finite `TicketME` to `InfTicketME` with identical
user state family and callbacks. -/
abbrev infCollection {n : Nat} (U : Collection (signature n)) : Collection (infSignature n) where
  User := U.User
  region := U.region
  start := U.start
  init := U.init
  remainder := U.remainder
  send := U.send
  receive := U.receive
  internal := U.internal
  receptive := U.receptive
  sends := U.sends
  receives := U.receives
  silent := U.silent

/-- Retype any user collection from `InfTicketME` to `QueueME` with identical
user state family and callbacks. -/
abbrev queueCollection {n : Nat} (U : Collection (infSignature n)) :
    Collection (QueueME.signature n) where
  User := U.User
  region := U.region
  start := U.start
  init := U.init
  remainder := U.remainder
  send := U.send
  receive := U.receive
  internal := U.internal
  receptive := U.receptive
  sends := U.sends
  receives := U.receives
  silent := U.silent

def infOfFinOp {n : Nat} {i : Fin n} :
    Op (ports (signature n)) i → Op (ports (infSignature n)) i
  | .port d b => .port d b
  | .internal e => nomatch e
  | .access x a => .access x a
  | .user e => nomatch e

def finOfInfOp {n : Nat} {i : Fin n} :
    Op (ports (infSignature n)) i → Op (ports (signature n)) i
  | .port d b => .port d b
  | .internal e => nomatch e
  | .access x a => .access x a
  | .user e => nomatch e

def infOfFinLabel {n : Nat} (a : Label (signature n)) : Label (infSignature n) :=
  ⟨a.1, infOfFinOp a.2⟩

def finOfInfLabel {n : Nat} (a : Label (infSignature n)) : Label (signature n) :=
  ⟨a.1, finOfInfOp a.2⟩

theorem processOp_infOfFinOp {n : Nat} {i : Fin n} (op : Op (ports (signature n)) i) :
    processOp (infOfFinOp op) = processOp op := by
  cases op with
  | port d b => cases d <;> rfl
  | internal e => exact nomatch e
  | access x a => rfl
  | user e => exact nomatch e

theorem processOp_finOfInfOp {n : Nat} {i : Fin n} (op : Op (ports (infSignature n)) i) :
    processOp (finOfInfOp op) = processOp op := by
  cases op with
  | port d b => cases d <;> rfl
  | internal e => exact nomatch e
  | access x a => rfl
  | user e => exact nomatch e

theorem finOfInfOp_infOfFinOp {n : Nat} {i : Fin n} (op : Op (ports (signature n)) i) :
    finOfInfOp (infOfFinOp op) = op := by
  cases op with
  | port d b => rfl
  | internal e => exact nomatch e
  | access x a => rfl
  | user e => exact nomatch e

theorem infOfFinOp_finOfInfOp {n : Nat} {i : Fin n} (op : Op (ports (infSignature n)) i) :
    infOfFinOp (finOfInfOp op) = op := by
  cases op with
  | port d b => rfl
  | internal e => exact nomatch e
  | access x a => rfl
  | user e => exact nomatch e

def toQueuePC : PC → QueueME.PC
  | .rem       => .rem
  | .enter     => .enter
  | .test      => .test
  | .leaveTry  => .leaveTry
  | .crit      => .crit
  | .reset     => .reset
  | .leaveExit => .leaveExit

theorem toQueuePC_region (p : PC) : (toQueuePC p).region = p.region := by
  cases p <;> rfl

theorem toQueuePC_queued (p : PC) : (toQueuePC p).queued = p.queued := by
  cases p <;> rfl

theorem toQueuePC_holds (p : PC) : (toQueuePC p).holds = p.holds := by
  cases p <;> rfl

def toQueueRMW : RMWOp → QueueME.RMWOp
  | .enter => .enter
  | .test  => .test
  | .reset => .reset

def queueOfInfOp {n : Nat} {i : Fin n} :
    Op (ports (infSignature n)) i → Op (ports (QueueME.signature n)) i
  | .port d b => .port d b
  | .internal e => nomatch e
  | .access _ a => .access .queue (toQueueRMW a)
  | .user e => nomatch e

def queueOfInfLabel {n : Nat} (a : Label (infSignature n)) : Label (QueueME.signature n) :=
  ⟨a.1, queueOfInfOp a.2⟩

theorem processOp_queueOfInfOp {n : Nat} {i : Fin n} (op : Op (ports (infSignature n)) i) :
    processOp (queueOfInfOp op) = processOp op := by
  cases op with
  | port d b => cases d <;> rfl
  | internal e => exact nomatch e
  | access x a => cases a <;> rfl
  | user e => exact nomatch e

theorem queueOfInfOp_eq_port_output_iff {n : Nat} {i : Fin n}
    (op : Op (ports (infSignature n)) i) (b : Reply) :
    queueOfInfOp op = .port .output b ↔ op = .port .output b := by
  cases op with
  | port d b' =>
    cases d with
    | input => simp [queueOfInfOp]
    | output => simp [queueOfInfOp]
  | internal e => exact nomatch e
  | access x a => cases a <;> simp [queueOfInfOp]
  | user e => exact nomatch e

theorem infOfFinOp_eq_port_output_iff {n : Nat} {i : Fin n}
    (op : Op (ports (signature n)) i) (b : Reply) :
    infOfFinOp op = .port .output b ↔ op = .port .output b := by
  cases op with
  | port d b' =>
    cases d with
    | input => simp [infOfFinOp]
    | output => simp [infOfFinOp]
  | internal e => exact nomatch e
  | access x a => simp [infOfFinOp]
  | user e => exact nomatch e

theorem finOfInfOp_eq_port_output_iff {n : Nat} {i : Fin n}
    (op : Op (ports (infSignature n)) i) (b : Reply) :
    finOfInfOp op = .port .output b ↔ op = .port .output b := by
  cases op with
  | port d b' =>
    cases d with
    | input => simp [finOfInfOp]
    | output => simp [finOfInfOp]
  | internal e => exact nomatch e
  | access x a => simp [finOfInfOp]
  | user e => exact nomatch e

attribute [local simp] infOfFinLabel finOfInfLabel queueOfInfLabel infOfFinOp finOfInfOp queueOfInfOp toQueueRMW

/-! ### Lemma 10.46: Simulation Relation Between `InfTicketME` and Finite `TicketME` -/

/-- Lynch (1996), §10.9.4, Lemma 10.46 state relation between `InfTicketME` and
finite `TicketME`: identical user states and PCs, modulo-`n` projection of
`(next, granted)`, and `Option.map (ofNatFin hn)` of each process ticket. -/
structure SimRel {n : Nat} (hn : 0 < n) {U : Collection (signature n)}
    (s_inf : Config (infCollection U)) (s_fin : Config U) : Prop where
  users : s_fin.2 = s_inf.2
  pc : ∀ i, pcAt s_fin i = infPcAt s_inf i
  ticket : ∀ i, ticketAt s_fin i = (infTicketAt s_inf i).map (ofNatFin hn)
  next : nextAt s_fin = ofNatFin hn (infNextAt s_inf)
  granted : grantedAt s_fin = ofNatFin hn (infGrantedAt s_inf)

/-- Functional projection from an `InfTicketME` process state to a finite `TicketME` process state. -/
def projFinProc {n : Nat} (hn : 0 < n) (p : InfProc) : ProcState n :=
  ⟨p.pc, p.ticket.map (ofNatFin hn)⟩

/-- Functional projection from an `InfTicketME` configuration to a finite `TicketME` configuration. -/
def projFinState {n : Nat} (hn : 0 < n) {U : Collection (signature n)}
    (s : Config (infCollection U)) : Config U :=
  (⟨fun i => projFinProc hn (s.1.proc i),
    fun _ => (ofNatFin hn (infNextAt s), ofNatFin hn (infGrantedAt s))⟩,
   s.2)

theorem simRel_projFinState {n : Nat} (hn : 0 < n) {U : Collection (signature n)}
    (s : Config (infCollection U)) : SimRel hn s (projFinState hn s) where
  users := rfl
  pc _ := rfl
  ticket _ := rfl
  next := rfl
  granted := rfl

theorem simRel_iff_eq_projFinState {n : Nat} (hn : 0 < n) {U : Collection (signature n)}
    {s_inf : Config (infCollection U)} {s_fin : Config U} :
    SimRel hn s_inf s_fin ↔ s_fin = projFinState hn s_inf := by
  constructor
  · intro h
    apply Prod.ext
    · apply SystemState.ext
      · funext i
        apply ProcState.ext
        · exact h.pc i
        · exact h.ticket i
      · funext x
        cases x
        exact Prod.ext h.next h.granted
    · exact h.users
  · rintro rfl
    exact simRel_projFinState hn s_inf

/-- Initial `InfTicketME` state matching a given finite `TicketME` configuration. -/
def initInfState {n : Nat} {U : Collection (signature n)} (s : Config U) :
    Config (infCollection U) :=
  (⟨fun _ => ⟨.rem, none⟩, fun _ => (0, 0)⟩, s.2)

theorem sim_init_fin_to_inf {n : Nat} (hn : 0 < n) {U : Collection (signature n)}
    {s_fin : Config U} (hinit : (closed (machine n hn) U).initial s_fin) :
    (closed (infMachine n) (infCollection U)).initial (initInfState s_fin) ∧
      SimRel hn (initInfState s_fin) s_fin := by
  refine ⟨⟨⟨fun _ => rfl, fun _ => rfl⟩, hinit.2⟩, ?_⟩
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro i
    have hp : s_fin.1.proc i = ⟨.rem, none⟩ := hinit.1.1 i
    simp [pcAt, infPcAt, initInfState, hp]
  · intro i
    have hp : s_fin.1.proc i = ⟨.rem, none⟩ := hinit.1.1 i
    simp [ticketAt, infTicketAt, initInfState, hp]
  · have hc : s_fin.1.heap .cell = (zeroFin hn, zeroFin hn) := hinit.1.2 .cell
    simp [nextAt, infNextAt, initInfState, hc, ofNatFin_zero]
  · have hc : s_fin.1.heap .cell = (zeroFin hn, zeroFin hn) := hinit.1.2 .cell
    simp [grantedAt, infGrantedAt, initInfState, hc, ofNatFin_zero]

theorem sim_init_inf_to_fin {n : Nat} (hn : 0 < n) {U : Collection (signature n)}
    {s_inf : Config (infCollection U)}
    (hinit : (closed (infMachine n) (infCollection U)).initial s_inf) :
    (closed (machine n hn) U).initial (projFinState hn s_inf) ∧
      SimRel hn s_inf (projFinState hn s_inf) := by
  refine ⟨⟨⟨?_, ?_⟩, hinit.2⟩, simRel_projFinState hn s_inf⟩
  · intro i
    have hp : s_inf.1.proc i = ⟨.rem, none⟩ := hinit.1.1 i
    simp [machine, projFinState, projFinProc, hp]
  · intro x
    cases x
    have hc : s_inf.1.heap .cell = (0, 0) := hinit.1.2 .cell
    simp [machine, projFinState, infNextAt, infGrantedAt, hc, ofNatFin_zero]

/-- Deterministic single-step lift of a finite `TicketME` transition `(a, t_fin)`
onto a related `InfTicketME` state `s_inf`. -/
def stepInfState {n : Nat} {U : Collection (signature n)}
    (s_inf : Config (infCollection U)) (a : Label (signature n)) (t_fin : Config U) :
    Config (infCollection U) :=
  match a with
  | ⟨i, .port .input .tryEntry⟩ =>
    (⟨Function.update s_inf.1.proc i
        (if (s_inf.1.proc i).pc = .rem then { s_inf.1.proc i with pc := .enter } else s_inf.1.proc i),
      s_inf.1.heap⟩, t_fin.2)
  | ⟨i, .port .input .release⟩ =>
    (⟨Function.update s_inf.1.proc i
        (if (s_inf.1.proc i).pc = .crit then { s_inf.1.proc i with pc := .reset } else s_inf.1.proc i),
      s_inf.1.heap⟩, t_fin.2)
  | ⟨i, .port .output .grant⟩ =>
    (⟨Function.update s_inf.1.proc i { s_inf.1.proc i with pc := .crit }, s_inf.1.heap⟩, t_fin.2)
  | ⟨i, .port .output .done⟩ =>
    (⟨Function.update s_inf.1.proc i { s_inf.1.proc i with pc := .rem }, s_inf.1.heap⟩, t_fin.2)
  | ⟨i, .access .cell .enter⟩ =>
    (⟨Function.update s_inf.1.proc i
        ⟨if infNextAt s_inf = infGrantedAt s_inf then .leaveTry else .test, some (infNextAt s_inf)⟩,
      fun _ => (infNextAt s_inf + 1, infGrantedAt s_inf)⟩, t_fin.2)
  | ⟨i, .access .cell .test⟩ =>
    (⟨Function.update s_inf.1.proc i
        ⟨if (s_inf.1.proc i).ticket = some (infGrantedAt s_inf) then .leaveTry else .test,
          (s_inf.1.proc i).ticket⟩,
      s_inf.1.heap⟩, t_fin.2)
  | ⟨i, .access .cell .reset⟩ =>
    (⟨Function.update s_inf.1.proc i ⟨.leaveExit, none⟩,
      fun _ => (infNextAt s_inf, infGrantedAt s_inf + 1)⟩, t_fin.2)
  | ⟨_, .internal e⟩ => nomatch e
  | ⟨_, .user e⟩ => nomatch e

/-- Lemma 10.46 (backward / lifting direction): every step of finite `TicketME` from a
state related to an `InfInv` state lifts to an exact matching step of `InfTicketME`. -/
theorem sim_step_fin_to_inf {n : Nat} (hn : 0 < n) {U : Collection (signature n)}
    {s_inf : Config (infCollection U)} {s_fin t_fin : Config U} {a : Label (signature n)}
    (hinv : InfInv s_inf) (hsim : SimRel hn s_inf s_fin)
    (st : (closed (machine n hn) U).step s_fin a t_fin) :
    (closed (infMachine n) (infCollection U)).step s_inf (infOfFinLabel a)
        (stepInfState s_inf a t_fin) ∧
      SimRel hn (stepInfState s_inf a t_fin) t_fin := by
  rcases a with ⟨i, op⟩
  rcases st with ⟨⟨hpe, hother_proc⟩, hint, hother_user⟩
  have husers : s_fin.2 = s_inf.2 := hsim.users
  have samePc := hsim.pc
  have sameTicket := hsim.ticket
  have sameNext := hsim.next
  have sameGranted := hsim.granted
  simp only [pcAt, infPcAt] at samePc
  simp only [ticketAt, infTicketAt] at sameTicket
  simp only [nextAt, infNextAt] at sameNext
  simp only [grantedAt, infGrantedAt] at sameGranted
  cases op with
  | internal e => exact nomatch e
  | user e => exact nomatch e
  | port d b =>
    rcases hpe with ⟨hport, hheap⟩
    cases d with
    | input =>
      cases b with
      | tryEntry =>
        refine ⟨⟨⟨⟨by simp [stepInfState, infMachine, infPortStep], rfl⟩,
            fun j hj => by simp [stepInfState, Function.update_of_ne (show j ≠ i from hj)]⟩,
          by simpa [stepInfState, interaction, infCollection, husers] using hint,
          fun j hj => by simpa [stepInfState, husers] using hother_user j hj⟩, ?_⟩
        refine ⟨rfl, ?_, ?_, ?_, ?_⟩
        · intro j
          by_cases hj : j = i
          · subst j
            have hpc := hsim.pc i
            simp only [pcAt, infPcAt, stepInfState, Function.update_self]
            rw [hport]
            simp only [pcAt, infPcAt] at hpc
            rw [hpc]
            split_ifs <;> first | exact samePc i | rfl
          · simp [pcAt, infPcAt, stepInfState, hother_proc j hj, Function.update_of_ne (show j ≠ i from hj), samePc j]
        · intro j
          by_cases hj : j = i
          · subst j
            have hpc := hsim.pc i
            have htk := hsim.ticket i
            simp only [ticketAt, infTicketAt, stepInfState, Function.update_self]
            rw [hport]
            simp only [pcAt, infPcAt] at hpc
            simp only [ticketAt, infTicketAt] at htk
            rw [hpc]
            split_ifs <;> simpa using htk
          · simp [ticketAt, infTicketAt, stepInfState, hother_proc j hj, Function.update_of_ne (show j ≠ i from hj), sameTicket j]
        · simp [nextAt, infNextAt, stepInfState, hheap, sameNext]
        · simp [grantedAt, infGrantedAt, stepInfState, hheap, sameGranted]
      | release =>
        refine ⟨⟨⟨⟨by simp [stepInfState, infMachine, infPortStep], rfl⟩,
            fun j hj => by simp [stepInfState, Function.update_of_ne (show j ≠ i from hj)]⟩,
          by simpa [stepInfState, interaction, infCollection, husers] using hint,
          fun j hj => by simpa [stepInfState, husers] using hother_user j hj⟩, ?_⟩
        refine ⟨rfl, ?_, ?_, ?_, ?_⟩
        · intro j
          by_cases hj : j = i
          · subst j
            have hpc := hsim.pc i
            simp only [pcAt, infPcAt, stepInfState, Function.update_self]
            rw [hport]
            simp only [pcAt, infPcAt] at hpc
            rw [hpc]
            split_ifs <;> first | exact samePc i | rfl
          · simp [pcAt, infPcAt, stepInfState, hother_proc j hj, Function.update_of_ne (show j ≠ i from hj), samePc j]
        · intro j
          by_cases hj : j = i
          · subst j
            have hpc := hsim.pc i
            have htk := hsim.ticket i
            simp only [ticketAt, infTicketAt, stepInfState, Function.update_self]
            rw [hport]
            simp only [pcAt, infPcAt] at hpc
            simp only [ticketAt, infTicketAt] at htk
            rw [hpc]
            split_ifs <;> simpa using htk
          · simp [ticketAt, infTicketAt, stepInfState, hother_proc j hj, Function.update_of_ne (show j ≠ i from hj), sameTicket j]
        · simp [nextAt, infNextAt, stepInfState, hheap, sameNext]
        · simp [grantedAt, infGrantedAt, stepInfState, hheap, sameGranted]
    | output =>
      cases b with
      | grant =>
        rcases hport with ⟨hlt_fin, hpi_fin⟩
        have hlt_inf : (s_inf.1.proc i).pc = .leaveTry := (hsim.pc i).symm.trans hlt_fin
        refine ⟨⟨⟨⟨by simp [stepInfState, infMachine, infPortStep, hlt_inf], rfl⟩,
            fun j hj => by simp [stepInfState, Function.update_of_ne (show j ≠ i from hj)]⟩,
          by simpa [stepInfState, interaction, infCollection, husers] using hint,
          fun j hj => by simpa [stepInfState, husers] using hother_user j hj⟩, ?_⟩
        refine ⟨rfl, ?_, ?_, ?_, ?_⟩
        · intro j
          by_cases hj : j = i
          · subst j; simp [pcAt, infPcAt, stepInfState, hpi_fin]
          · simp [pcAt, infPcAt, stepInfState, hother_proc j hj, Function.update_of_ne (show j ≠ i from hj), samePc j]
        · intro j
          by_cases hj : j = i
          · subst j
            have htk := hsim.ticket i
            simp [ticketAt, infTicketAt, stepInfState, hpi_fin] at htk ⊢
            exact htk
          · simp [ticketAt, infTicketAt, stepInfState, hother_proc j hj, Function.update_of_ne (show j ≠ i from hj), sameTicket j]
        · simp [nextAt, infNextAt, stepInfState, hheap, sameNext]
        · simp [grantedAt, infGrantedAt, stepInfState, hheap, sameGranted]
      | done =>
        rcases hport with ⟨hle_fin, hpi_fin⟩
        have hle_inf : (s_inf.1.proc i).pc = .leaveExit := (hsim.pc i).symm.trans hle_fin
        refine ⟨⟨⟨⟨by simp [stepInfState, infMachine, infPortStep, hle_inf], rfl⟩,
            fun j hj => by simp [stepInfState, Function.update_of_ne (show j ≠ i from hj)]⟩,
          by simpa [stepInfState, interaction, infCollection, husers] using hint,
          fun j hj => by simpa [stepInfState, husers] using hother_user j hj⟩, ?_⟩
        refine ⟨rfl, ?_, ?_, ?_, ?_⟩
        · intro j
          by_cases hj : j = i
          · subst j; simp [pcAt, infPcAt, stepInfState, hpi_fin]
          · simp [pcAt, infPcAt, stepInfState, hother_proc j hj, Function.update_of_ne (show j ≠ i from hj), samePc j]
        · intro j
          by_cases hj : j = i
          · subst j
            have htk := hsim.ticket i
            simp [ticketAt, infTicketAt, stepInfState, hpi_fin] at htk ⊢
            exact htk
          · simp [ticketAt, infTicketAt, stepInfState, hother_proc j hj, Function.update_of_ne (show j ≠ i from hj), sameTicket j]
        · simp [nextAt, infNextAt, stepInfState, hheap, sameNext]
        · simp [grantedAt, infGrantedAt, stepInfState, hheap, sameGranted]
  | access x rmw =>
    cases x
    rcases hpe with ⟨_, hout, _⟩
    have ht_users_i : t_fin.2 i = s_inf.2 i := by simpa [interaction, husers] using hint
    have ht_users_other : ∀ j, j ≠ i → t_fin.2 j = s_inf.2 j := fun j hj => by
      simpa [husers] using hother_user j hj
    cases rmw with
    | enter =>
      rcases hout with ⟨hp_fin, hcell_fin, hpi_fin⟩
      have hp_inf : infPcAt s_inf i = .enter := (hsim.pc i).symm.trans hp_fin
      have hstrict : infNextAt s_inf < infGrantedAt s_inf + n :=
        infInv_enter_next_lt_granted_add_n hinv hp_inf
      have hcond : nextAt s_fin = grantedAt s_fin ↔ infNextAt s_inf = infGrantedAt s_inf := by
        rw [hsim.next, hsim.granted]
        exact ofNatFin_eq_iff_of_window hn hinv.bounds.1 hstrict
      refine ⟨⟨⟨⟨hp_inf, ⟨hp_inf, rfl, by simp [stepInfState, infNextAt, infGrantedAt] <;> rfl⟩,
            fun y hy => by cases y; exact (hy rfl).elim⟩,
          fun j hj => by simp [stepInfState, Function.update_of_ne (show j ≠ i from hj)]⟩,
        ht_users_i, ht_users_other⟩, ?_⟩
      refine ⟨rfl, ?_, ?_, ?_, ?_⟩
      · intro j
        by_cases hj : j = i
        · subst j
          simp only [pcAt, infPcAt, stepInfState, Function.update_self]
          rw [hpi_fin]
          change (if nextAt s_fin = grantedAt s_fin then PC.leaveTry else PC.test) =
            (if infNextAt s_inf = infGrantedAt s_inf then PC.leaveTry else PC.test)
          by_cases hc : infNextAt s_inf = infGrantedAt s_inf
          · rw [ite_eq_left (hcond.mpr hc), ite_eq_left hc]
          · rw [ite_eq_right (fun h => hc (hcond.mp h)), ite_eq_right hc]
        · simp [pcAt, infPcAt, stepInfState, hother_proc j hj, Function.update_of_ne (show j ≠ i from hj), samePc j]
      · intro j
        by_cases hj : j = i
        · subst j
          simp only [ticketAt, infTicketAt, stepInfState, Function.update_self]
          rw [hpi_fin]
          simpa [Option.map, nextAt] using congrArg some hsim.next
        · simp [ticketAt, infTicketAt, stepInfState, hother_proc j hj, Function.update_of_ne (show j ≠ i from hj), sameTicket j]
      · simp only [nextAt, infNextAt, stepInfState]
        rw [hcell_fin]
        change incFin hn (nextAt s_fin) = ofNatFin hn (infNextAt s_inf + 1)
        rw [hsim.next, incFin_ofNatFin]
      · simp only [grantedAt, infGrantedAt, stepInfState]
        rw [hcell_fin]
        exact hsim.granted
    | test =>
      rcases hout with ⟨hp_fin, hcell_fin, hpi_fin⟩
      have hp_inf : infPcAt s_inf i = .test := (hsim.pc i).symm.trans hp_fin
      have hsome : (infTicketAt s_inf i).isSome :=
        (hinv.ticketSomeIff i).mpr (by simp [hp_inf, PC.queued])
      obtain ⟨ti, hti⟩ := Option.isSome_iff_exists.mp hsome
      have hrange := hinv.ticketRange i ti hti
      have hti_lt : ti < infGrantedAt s_inf + n :=
        Nat.lt_of_lt_of_le hrange.2 hinv.bounds.2
      have hcond : ticketAt s_fin i = some (grantedAt s_fin) ↔
          infTicketAt s_inf i = some (infGrantedAt s_inf) := by
        rw [hsim.ticket i, hsim.granted, hti]
        simp only [Option.map_some, Option.some.injEq]
        exact ofNatFin_eq_iff_of_window hn hrange.1 hti_lt
      refine ⟨⟨⟨⟨hp_inf, ⟨hp_inf, rfl, by simp [stepInfState, infGrantedAt] <;> rfl⟩,
            fun _ _ => rfl⟩,
          fun j hj => by simp [stepInfState, Function.update_of_ne (show j ≠ i from hj)]⟩,
        ht_users_i, ht_users_other⟩, ?_⟩
      refine ⟨rfl, ?_, ?_, ?_, ?_⟩
      · intro j
        by_cases hj : j = i
        · subst j
          simp only [pcAt, infPcAt, stepInfState, Function.update_self]
          rw [hpi_fin]
          change (if ticketAt s_fin i = some (grantedAt s_fin) then PC.leaveTry else PC.test) =
            (if infTicketAt s_inf i = some (infGrantedAt s_inf) then PC.leaveTry else PC.test)
          by_cases hc : infTicketAt s_inf i = some (infGrantedAt s_inf)
          · rw [ite_eq_left (hcond.mpr hc), ite_eq_left hc]
          · rw [ite_eq_right (fun h => hc (hcond.mp h)), ite_eq_right hc]
        · simp [pcAt, infPcAt, stepInfState, hother_proc j hj, Function.update_of_ne (show j ≠ i from hj), samePc j]
      · intro j
        by_cases hj : j = i
        · subst j
          simp only [ticketAt, infTicketAt, stepInfState, Function.update_self]
          rw [hpi_fin]
          exact hsim.ticket i
        · simp [ticketAt, infTicketAt, stepInfState, hother_proc j hj, Function.update_of_ne (show j ≠ i from hj), sameTicket j]
      · simp only [nextAt, infNextAt, stepInfState]
        rw [hcell_fin]
        exact hsim.next
      · simp only [grantedAt, infGrantedAt, stepInfState]
        rw [hcell_fin]
        exact hsim.granted
    | reset =>
      rcases hout with ⟨hp_fin, hcell_fin, hpi_fin⟩
      have hp_inf : infPcAt s_inf i = .reset := (hsim.pc i).symm.trans hp_fin
      refine ⟨⟨⟨⟨hp_inf, ⟨hp_inf, rfl, by simp [stepInfState]⟩,
            fun y hy => by cases y; exact (hy rfl).elim⟩,
          fun j hj => by simp [stepInfState, Function.update_of_ne (show j ≠ i from hj)]⟩,
        ht_users_i, ht_users_other⟩, ?_⟩
      refine ⟨rfl, ?_, ?_, ?_, ?_⟩
      · intro j
        by_cases hj : j = i
        · subst j; simp [pcAt, infPcAt, stepInfState, hpi_fin]
        · simp [pcAt, infPcAt, stepInfState, hother_proc j hj, Function.update_of_ne (show j ≠ i from hj), samePc j]
      · intro j
        by_cases hj : j = i
        · subst j; simp [ticketAt, infTicketAt, stepInfState, hpi_fin]
        · simp [ticketAt, infTicketAt, stepInfState, hother_proc j hj, Function.update_of_ne (show j ≠ i from hj), sameTicket j]
      · simp only [nextAt, infNextAt, stepInfState]
        rw [hcell_fin]
        exact hsim.next
      · simp only [grantedAt, infGrantedAt, stepInfState]
        rw [hcell_fin]
        change incFin hn (grantedAt s_fin) = ofNatFin hn (infGrantedAt s_inf + 1)
        rw [hsim.granted, incFin_ofNatFin]

/-- Lemma 10.46 (forward / projection direction): every step of `InfTicketME` from an
`InfInv` state projects to an exact matching step of finite `TicketME`. -/
theorem sim_step_inf_to_fin {n : Nat} (hn : 0 < n) {U : Collection (signature n)}
    {s_inf t_inf : Config (infCollection U)} {s_fin : Config U} {a : Label (infSignature n)}
    (hinv : InfInv s_inf) (hsim : SimRel hn s_inf s_fin)
    (st : (closed (infMachine n) (infCollection U)).step s_inf a t_inf) :
    (closed (machine n hn) U).step s_fin (finOfInfLabel a) (projFinState hn t_inf) ∧
      SimRel hn t_inf (projFinState hn t_inf) := by
  obtain rfl := (simRel_iff_eq_projFinState hn).mp hsim
  refine ⟨?_, simRel_projFinState hn t_inf⟩
  rcases a with ⟨i, op⟩
  rcases st with ⟨⟨hpe, hother_proc⟩, hint, hother_user⟩
  cases op with
  | internal e => exact nomatch e
  | user e => exact nomatch e
  | port d b =>
    rcases hpe with ⟨hport, hheap⟩
    have hheap_eq : (projFinState hn t_inf).1.heap = (projFinState hn s_inf).1.heap := by
      funext x
      simp [projFinState, infNextAt, infGrantedAt, hheap]
    have hother_fin : ∀ j, j ≠ i → (projFinState hn t_inf).1.proc j = (projFinState hn s_inf).1.proc j := by
      intro j hj
      simp [projFinState, hother_proc j hj]
    cases d with
    | input =>
      cases b with
      | tryEntry =>
        refine ⟨⟨⟨?_, hheap_eq⟩, hother_fin⟩, hint, hother_user⟩
        change projFinProc hn (t_inf.1.proc i) =
          if (projFinProc hn (s_inf.1.proc i)).pc = .rem
          then { projFinProc hn (s_inf.1.proc i) with pc := .enter }
          else projFinProc hn (s_inf.1.proc i)
        rw [hport]
        simp only [projFinProc]
        by_cases hp : (s_inf.1.proc i).pc = .rem <;> simp [hp]
      | release =>
        refine ⟨⟨⟨?_, hheap_eq⟩, hother_fin⟩, hint, hother_user⟩
        change projFinProc hn (t_inf.1.proc i) =
          if (projFinProc hn (s_inf.1.proc i)).pc = .crit
          then { projFinProc hn (s_inf.1.proc i) with pc := .reset }
          else projFinProc hn (s_inf.1.proc i)
        rw [hport]
        simp only [projFinProc]
        by_cases hp : (s_inf.1.proc i).pc = .crit <;> simp [hp]
    | output =>
      cases b with
      | grant =>
        rcases hport with ⟨hlt, hpi⟩
        refine ⟨⟨⟨⟨hlt, ?_⟩, hheap_eq⟩, hother_fin⟩, hint, hother_user⟩
        simp [projFinState, projFinProc, hpi]
      | done =>
        rcases hport with ⟨hle, hpi⟩
        refine ⟨⟨⟨⟨hle, ?_⟩, hheap_eq⟩, hother_fin⟩, hint, hother_user⟩
        simp [projFinState, projFinProc, hpi]
  | access x rmw =>
    cases x
    rcases hpe with ⟨_, hout, _⟩
    have hother_fin : ∀ j, j ≠ i → (projFinState hn t_inf).1.proc j = (projFinState hn s_inf).1.proc j := by
      intro j hj
      simp [projFinState, hother_proc j hj]
    cases rmw with
    | enter =>
      rcases hout with ⟨hp, hcell, hpi⟩
      have hstrict : infNextAt s_inf < infGrantedAt s_inf + n :=
        infInv_enter_next_lt_granted_add_n hinv hp
      have hcond : ofNatFin hn (infNextAt s_inf) = ofNatFin hn (infGrantedAt s_inf) ↔
          infNextAt s_inf = infGrantedAt s_inf :=
        ofNatFin_eq_iff_of_window hn hinv.bounds.1 hstrict
      refine ⟨⟨⟨hp, ⟨hp, ?_, ?_⟩, fun y hy => by cases y; exact (hy rfl).elim⟩, hother_fin⟩,
        hint, hother_user⟩
      · simp only [projFinState, infNextAt, infGrantedAt, hcell, incFin_ofNatFin]
      · simp [projFinState, projFinProc, hpi, infNextAt, infGrantedAt]
        change (if infNextAt s_inf = infGrantedAt s_inf then PC.leaveTry else PC.test) =
          (if ofNatFin hn (infNextAt s_inf) = ofNatFin hn (infGrantedAt s_inf) then PC.leaveTry else PC.test)
        by_cases hc : infNextAt s_inf = infGrantedAt s_inf
        · simp only [ite_eq_left hc, ite_eq_left (hcond.mpr hc)]
        · simp only [ite_eq_right hc, ite_eq_right (fun h => hc (hcond.mp h))]
    | test =>
      rcases hout with ⟨hp, hcell, hpi⟩
      have hsome : (infTicketAt s_inf i).isSome :=
        (hinv.ticketSomeIff i).mpr (by simp [infPcAt, hp, PC.queued])
      obtain ⟨ti, hti⟩ := Option.isSome_iff_exists.mp hsome
      have hrange := hinv.ticketRange i ti hti
      have hti_lt : ti < infGrantedAt s_inf + n :=
        Nat.lt_of_lt_of_le hrange.2 hinv.bounds.2
      have hcond : (infTicketAt s_inf i).map (ofNatFin hn) = some (ofNatFin hn (infGrantedAt s_inf)) ↔
          infTicketAt s_inf i = some (infGrantedAt s_inf) := by
        rw [hti]
        simp only [Option.map_some, Option.some.injEq]
        exact ofNatFin_eq_iff_of_window hn hrange.1 hti_lt
      refine ⟨⟨⟨hp, ⟨hp, ?_, ?_⟩, fun y hy => by cases y; exact (hy rfl).elim⟩, hother_fin⟩,
        hint, hother_user⟩
      · simp only [projFinState, infNextAt, infGrantedAt, hcell]
      · simp only [finOfInfLabel, finOfInfOp, projFinState, projFinProc, hpi, infGrantedAt]
        apply ProcState.ext
        · change (if infTicketAt s_inf i = some (infGrantedAt s_inf) then PC.leaveTry else PC.test) =
            (if (infTicketAt s_inf i).map (ofNatFin hn) = some (ofNatFin hn (infGrantedAt s_inf))
             then PC.leaveTry else PC.test)
          by_cases hc : infTicketAt s_inf i = some (infGrantedAt s_inf)
          · simp only [ite_eq_left hc, ite_eq_left (hcond.mpr hc)]
          · simp only [ite_eq_right hc, ite_eq_right (fun h => hc (hcond.mp h))]
        · rfl
    | reset =>
      rcases hout with ⟨hp, hcell, hpi⟩
      refine ⟨⟨⟨hp, ⟨hp, ?_, ?_⟩, fun y hy => by cases y; exact (hy rfl).elim⟩, hother_fin⟩,
        hint, hother_user⟩
      · simp only [projFinState, infNextAt, infGrantedAt, hcell, incFin_ofNatFin]
      · simp [projFinState, projFinProc, hpi]

/-- Related states have identical process enabledness. -/
theorem sim_enabled_iff {n : Nat} (hn : 0 < n) {U : Collection (signature n)}
    {s_inf : Config (infCollection U)} {s_fin : Config U}
    (hsim : SimRel hn s_inf s_fin) (i : Fin n) :
    Enabled (machine n hn) U s_fin i ↔ Enabled (infMachine n) (infCollection U) s_inf i := by
  rw [enabled_iff_active hn, inf_enabled_iff_active, hsim.pc i]

/-- Lynch (1996), §10.9.4, Lemma 10.46 summary: `SimRel` matches initial states,
preserves transitions 1-for-1 in both directions on `InfInv` states, and preserves
process enabledness. -/
theorem lemma_10_46 {n : Nat} (hn : 0 < n) (U : Collection (signature n)) :
    (∀ s_fin, (closed (machine n hn) U).initial s_fin →
      ∃ s_inf, (closed (infMachine n) (infCollection U)).initial s_inf ∧ SimRel hn s_inf s_fin) ∧
    (∀ s_inf, (closed (infMachine n) (infCollection U)).initial s_inf →
      ∃ s_fin, (closed (machine n hn) U).initial s_fin ∧ SimRel hn s_inf s_fin) ∧
    (∀ s_inf s_fin a t_fin, InfInv s_inf → SimRel hn s_inf s_fin →
      (closed (machine n hn) U).step s_fin a t_fin →
      ∃ t_inf, (closed (infMachine n) (infCollection U)).step s_inf (infOfFinLabel a) t_inf ∧
        SimRel hn t_inf t_fin) ∧
    (∀ s_inf s_fin a t_inf, InfInv s_inf → SimRel hn s_inf s_fin →
      (closed (infMachine n) (infCollection U)).step s_inf a t_inf →
      ∃ t_fin, (closed (machine n hn) U).step s_fin (finOfInfLabel a) t_fin ∧
        SimRel hn t_inf t_fin) ∧
    (∀ s_inf s_fin i, SimRel hn s_inf s_fin →
      (Enabled (machine n hn) U s_fin i ↔ Enabled (infMachine n) (infCollection U) s_inf i)) :=
  ⟨fun s h => ⟨initInfState s, sim_init_fin_to_inf hn h⟩,
   fun s h => ⟨projFinState hn s, sim_init_inf_to_fin hn h⟩,
   fun s_inf s_fin a t_fin hi hs st => ⟨stepInfState s_inf a t_fin, sim_step_fin_to_inf hn hi hs st⟩,
   fun s_inf s_fin a t_inf hi hs st => ⟨projFinState hn t_inf, sim_step_inf_to_fin hn hi hs st⟩,
   fun _ _ i hs => sim_enabled_iff hn hs i⟩

/-! ### Lockstep Finite and Infinite Path Lifting (`TicketME` ↔ `InfTicketME`) -/

def liftState {n : Nat} {U : Collection (signature n)} (r : ClosedRun U) :
    Nat → Config (infCollection U)
  | 0 => initInfState r.start
  | k + 1 =>
    match r.events.get? k with
    | some (a, t) => stepInfState (liftState r k) a t
    | none => liftState r k

def liftEvents {n : Nat} {U : Collection (signature n)} (r : ClosedRun U) :
    Word (Label (infSignature n) × Config (infCollection U)) where
  get? k := (r.events.get? k).map (fun e => (infOfFinLabel e.1, stepInfState (liftState r k) e.1 e.2))
  noHoles := by
    intro i j hij hj
    simp only [Option.isSome_map] at hj ⊢
    exact r.events.noHoles hij hj

/-- Lockstep lift of any finite or infinite `TicketME` execution path to `InfTicketME`,
preserving every event index. -/
def liftPath {n : Nat} {U : Collection (signature n)} (r : ClosedRun U) :
    InfClosedRun (infCollection U) :=
  ⟨initInfState r.start, liftEvents r⟩

theorem liftPath_stateAt {n : Nat} {U : Collection (signature n)} (r : ClosedRun U) (k : Nat) :
    (liftPath r).stateAt k = liftState r k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases h : r.events.get? k with
    | none => simpa only [Path.stateAt, liftPath, liftEvents, liftState, h, Option.map_none] using ih
    | some e => simp [Path.stateAt, liftPath, liftEvents, liftState, h]

theorem liftPath_inv_and_sim {n : Nat} (hn : 0 < n) {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n hn) U)) (k : Nat) :
    InfInv (liftState r k) ∧ SimRel hn (liftState r k) (r.stateAt k) := by
  induction k with
  | zero =>
    obtain ⟨hinit, hsim⟩ := sim_init_fin_to_inf hn run.1
    exact ⟨infInv_init hinit, hsim⟩
  | succ k ih =>
    rcases ih with ⟨hinv, hsim⟩
    cases h : r.events.get? k with
    | none =>
      simpa [Path.stateAt, liftState, h] using And.intro hinv hsim
    | some e =>
      rcases e with ⟨a, t⟩
      have st : (closed (machine n hn) U).step (r.stateAt k) a t := run.2 k a t h
      obtain ⟨st_inf, hsim'⟩ := sim_step_fin_to_inf hn hinv hsim st
      simpa [Path.stateAt, liftState, h] using And.intro (infInv_step hinv st_inf) hsim'

theorem liftPath_isExecution {n : Nat} (hn : 0 < n) {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n hn) U)) :
    (liftPath r).IsExecution (closed (infMachine n) (infCollection U)) := by
  refine ⟨(sim_init_fin_to_inf hn run.1).1, ?_⟩
  intro k a_inf t_inf hk
  simp only [liftPath, liftEvents, Option.map_eq_some_iff] at hk
  rcases hk with ⟨⟨a, t⟩, he, heq⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  rw [liftPath_stateAt]
  obtain ⟨hinv, hsim⟩ := liftPath_inv_and_sim hn run k
  exact (sim_step_fin_to_inf hn hinv hsim (run.2 k a t he)).1

theorem liftPath_simRel {n : Nat} (hn : 0 < n) {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n hn) U)) (k : Nat) :
    SimRel hn ((liftPath r).stateAt k) (r.stateAt k) := by
  rw [liftPath_stateAt]
  exact (liftPath_inv_and_sim hn run k).2

theorem liftPath_at {n : Nat} (hn : 0 < n) {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n hn) U)) (k : Nat) (i : Fin n) :
    At (liftPath r) k i = At r k i := by
  have husers := (liftPath_simRel hn run k).users
  simp [At, regionAt, infCollection, husers]

theorem liftPath_replyAt_iff {n : Nat} {U : Collection (signature n)}
    (r : ClosedRun U) (k : Nat) (i : Fin n) (b : Reply) :
    ReplyAt (liftPath r) k i b ↔ ReplyAt r k i b := by
  constructor
  · rintro ⟨t_inf, hk⟩
    simp only [liftPath, liftEvents, Option.map_eq_some_iff] at hk
    rcases hk with ⟨⟨⟨j, op⟩, t⟩, he, heq⟩
    obtain ⟨ha, _⟩ := Prod.mk.inj heq
    have hji : j = i := congrArg Sigma.fst ha
    subst j
    have hop : infOfFinOp op = .port .output b := by
      change Sigma.mk i (infOfFinOp op) = Sigma.mk i (.port .output b) at ha
      exact eq_of_heq (Sigma.mk.inj ha).2
    rw [infOfFinOp_eq_port_output_iff] at hop
    subst hop
    exact ⟨t, he⟩
  · rintro ⟨t, hk⟩
    exact ⟨stepInfState (liftState r k) ⟨i, .port .output b⟩ t, by
      simp [liftPath, liftEvents, hk, infOfFinLabel, infOfFinOp]⟩

theorem liftPath_emits_iff {n : Nat} {U : Collection (signature n)}
    (r : ClosedRun U) (k : Nat) (b : Reply) :
    Emits (liftPath r) k b ↔ Emits r k b := by
  constructor
  · rintro ⟨i, t, hk⟩
    obtain ⟨t', ht'⟩ := (liftPath_replyAt_iff r k i b).mp ⟨t, hk⟩
    exact ⟨i, t', ht'⟩
  · rintro ⟨i, t, hk⟩
    obtain ⟨t', ht'⟩ := (liftPath_replyAt_iff r k i b).mpr ⟨t, hk⟩
    exact ⟨i, t', ht'⟩

theorem liftPath_enqueueAt_iff {n : Nat} {U : Collection (signature n)}
    (r : ClosedRun U) (k : Nat) (i : Fin n) :
    InfEnqueueAt (liftPath r) k i ↔ EnqueueAt r k i := by
  constructor
  · rintro ⟨t_inf, hk⟩
    simp only [liftPath, liftEvents, Option.map_eq_some_iff] at hk
    rcases hk with ⟨⟨⟨j, op⟩, t⟩, he, heq⟩
    obtain ⟨ha, _⟩ := Prod.mk.inj heq
    have hji : j = i := congrArg Sigma.fst ha
    subst j
    cases op with
    | port d b => simp [infOfFinLabel, infOfFinOp] at ha
    | internal e => exact nomatch e
    | user e => exact nomatch e
    | access x rmw =>
      cases x
      cases rmw with
      | enter => exact ⟨t, he⟩
      | test => simp [infOfFinLabel, infOfFinOp] at ha
      | reset => simp [infOfFinLabel, infOfFinOp] at ha
  · rintro ⟨t, hk⟩
    exact ⟨stepInfState (liftState r k) ⟨i, .access .cell .enter⟩ t, by
      simp [liftPath, liftEvents, hk, infOfFinLabel, infOfFinOp]⟩

/-- Forward projection of any finite or infinite `InfTicketME` path to finite `TicketME`. -/
def projFinEvents {n : Nat} (hn : 0 < n) {U : Collection (signature n)}
    (r : InfClosedRun (infCollection U)) :
    Word (Label (signature n) × Config U) where
  get? k := (r.events.get? k).map (fun e => (finOfInfLabel e.1, projFinState hn e.2))
  noHoles := by
    intro i j hij hj
    simp only [Option.isSome_map] at hj ⊢
    exact r.events.noHoles hij hj

def projFinPath {n : Nat} (hn : 0 < n) {U : Collection (signature n)}
    (r : InfClosedRun (infCollection U)) : ClosedRun U :=
  ⟨projFinState hn r.start, projFinEvents hn r⟩

theorem projFinPath_stateAt {n : Nat} (hn : 0 < n) {U : Collection (signature n)}
    (r : InfClosedRun (infCollection U)) (k : Nat) :
    (projFinPath hn r).stateAt k = projFinState hn (r.stateAt k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases h : r.events.get? k with
    | none => simpa only [Path.stateAt, projFinPath, projFinEvents, h, Option.map_none] using ih
    | some e => simp [Path.stateAt, projFinPath, projFinEvents, h]

theorem projFinPath_isExecution {n : Nat} (hn : 0 < n) {U : Collection (signature n)}
    {r : InfClosedRun (infCollection U)}
    (run : r.IsExecution (closed (infMachine n) (infCollection U))) :
    (projFinPath hn r).IsExecution (closed (machine n hn) U) := by
  refine ⟨(sim_init_inf_to_fin hn run.1).1, ?_⟩
  intro k a_fin t_fin hk
  simp only [projFinPath, projFinEvents, Option.map_eq_some_iff] at hk
  rcases hk with ⟨⟨a, t⟩, he, heq⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  rw [projFinPath_stateAt]
  exact (sim_step_inf_to_fin hn (infPath_inv run k) (simRel_projFinState hn _) (run.2 k a t he)).1

theorem projFinPath_at {n : Nat} (hn : 0 < n) {U : Collection (signature n)}
    (r : InfClosedRun (infCollection U)) (k : Nat) (i : Fin n) :
    At (projFinPath hn r) k i = At r k i := by
  simp [At, regionAt, projFinPath_stateAt, projFinState, infCollection]

theorem projFinPath_replyAt_iff {n : Nat} (hn : 0 < n) {U : Collection (signature n)}
    (r : InfClosedRun (infCollection U)) (k : Nat) (i : Fin n) (b : Reply) :
    ReplyAt (projFinPath hn r) k i b ↔ ReplyAt r k i b := by
  constructor
  · rintro ⟨t_fin, hk⟩
    simp only [projFinPath, projFinEvents, Option.map_eq_some_iff] at hk
    rcases hk with ⟨⟨⟨j, op⟩, t⟩, he, heq⟩
    obtain ⟨ha, _⟩ := Prod.mk.inj heq
    have hji : j = i := congrArg Sigma.fst ha
    subst j
    have hop : finOfInfOp op = .port .output b := by
      change Sigma.mk i (finOfInfOp op) = Sigma.mk i (.port .output b) at ha
      exact eq_of_heq (Sigma.mk.inj ha).2
    rw [finOfInfOp_eq_port_output_iff] at hop
    subst hop
    exact ⟨t, he⟩
  · rintro ⟨t, hk⟩
    exact ⟨projFinState hn t, by simp [projFinPath, projFinEvents, hk, finOfInfLabel, finOfInfOp]⟩

/-! ### Process Fairness Transport for `TicketME` and `InfTicketME` -/

def ProcessFair {n : Nat} (hn : 0 < n) {U : Collection (signature n)} (r : ClosedRun U) : Prop :=
  ∀ i k, (∀ l ≥ k, Enabled (machine n hn) U (r.stateAt l) i) →
    ∃ l ≥ k, ∃ op t, processOp op = true ∧ r.events.get? l = some (⟨i, op⟩, t)

def InfProcessFair {n : Nat} {U : Collection (infSignature n)} (r : InfClosedRun U) : Prop :=
  ∀ i k, (∀ l ≥ k, Enabled (infMachine n) U (r.stateAt l) i) →
    ∃ l ≥ k, ∃ op t, processOp op = true ∧ r.events.get? l = some (⟨i, op⟩, t)

theorem processFair_of_partition {n : Nat} (hn : 0 < n) {U : Collection (signature n)}
    {P : TaskPartition (closed (machine n hn) U)}
    (classes : ProcessTasks P) {r : ClosedRun U} (fair : r.Fair P) : ProcessFair hn r := by
  intro i k on
  obtain ⟨task, member⟩ := classes.process i
  rcases fair task with acts | off
  · obtain ⟨l, le, ⟨j, op⟩, t, he, mem⟩ := acts k
    obtain ⟨rfl, own⟩ := (member _).mp mem
    exact ⟨l, le, op, t, own, he⟩
  · obtain ⟨l, le, disabled⟩ := off k
    obtain ⟨a, t, own, st⟩ := on l le
    exact (disabled ⟨a, t, (member a).mpr own, st⟩).elim

theorem liftPath_processFair {n : Nat} (hn : 0 < n) {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n hn) U)) (pfair : ProcessFair hn r) :
    InfProcessFair (liftPath r) := by
  intro i k on
  have on_fin : ∀ l ≥ k, Enabled (machine n hn) U (r.stateAt l) i := fun l hl =>
    (sim_enabled_iff hn (liftPath_simRel hn run l) i).mpr (on l hl)
  obtain ⟨l, hlk, op, t, hown, he⟩ := pfair i k on_fin
  exact ⟨l, hlk, infOfFinOp op, stepInfState (liftState r l) ⟨i, op⟩ t,
    by rw [processOp_infOfFinOp]; exact hown,
    by simp [liftPath, liftEvents, he, infOfFinLabel]⟩

/-! ### Ghost-Queue Refinement from `InfTicketME` to `QueueME` -/

private theorem filterMap_congr_mem {α β : Type} {l : List α} {f g : α → Option β}
    (h : ∀ x ∈ l, f x = g x) : l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.filterMap_cons, h a (List.mem_cons_self ..)]
    cases g a with
    | none => exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    | some b => exact congrArg (List.cons b) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem filterMap_map_succ {β : Type} (l : List Nat) (f : Nat → Option β) :
    (l.map Nat.succ).filterMap f = l.filterMap (fun k => f (k + 1)) := by
  induction l with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons, List.filterMap_cons]
    cases f (a + 1) with
    | none => exact ih
    | some b => exact congrArg (List.cons b) ih

/-- Unique holder of ticket `t` in an `InfTicketME` state, if any. -/
noncomputable def ticketHolder {n : Nat} {U : Collection (infSignature n)}
    (s : Config U) (t : Nat) : Option (Fin n) :=
  letI := Classical.propDecidable (∃ i : Fin n, infTicketAt s i = some t)
  if h : ∃ i, infTicketAt s i = some t then some (Classical.choose h) else none

theorem ticketHolder_eq_some_iff {n : Nat} {U : Collection (infSignature n)} {s : Config U}
    (h : InfInv s) (t : Nat) (i : Fin n) :
    ticketHolder s t = some i ↔ infTicketAt s i = some t := by
  unfold ticketHolder
  constructor
  · intro heq
    split_ifs at heq with hex
    · have hi := Option.some.inj heq
      rw [← hi]
      exact Classical.choose_spec hex
  · intro hi
    have hex : ∃ j, infTicketAt s j = some t := ⟨i, hi⟩
    rw [dite_eq_left hex]
    exact congrArg some (h.ticketInjective _ i t (Classical.choose_spec hex) hi)

/-- Ghost queue reconstructed deterministically from an `InfTicketME` state:
the holders of tickets `granted, granted + 1, ..., next - 1` in order. -/
noncomputable def ghostQueue {n : Nat} {U : Collection (infSignature n)}
    (s : Config U) : List (Fin n) :=
  (List.range (infNextAt s - infGrantedAt s)).filterMap
    (fun k => ticketHolder s (infGrantedAt s + k))

theorem ghostQueue_congr {n : Nat} {U : Collection (infSignature n)} {s t : Config U}
    (hnxt : infNextAt t = infNextAt s) (hgr : infGrantedAt t = infGrantedAt s)
    (htick : ∀ i, infTicketAt t i = infTicketAt s i) :
    ghostQueue t = ghostQueue s := by
  unfold ghostQueue
  rw [hnxt, hgr]
  apply filterMap_congr_mem
  intro k _
  unfold ticketHolder
  have heq : (fun i => infTicketAt t i = some (infGrantedAt s + k)) =
      (fun i => infTicketAt s i = some (infGrantedAt s + k)) := by
    funext i; rw [htick i]
  classical
  exact congrArg (fun p : Fin n → Prop =>
    @dite (Option (Fin n)) (∃ i, p i) (Classical.propDecidable _)
      (fun h => some h.choose) (fun _ => none)) heq

theorem ghostQueue_init {n : Nat} {U : Collection (infSignature n)} {s : Config U}
    (hinit : (closed (infMachine n) U).initial s) : ghostQueue s = [] := by
  have hc : s.1.heap .cell = (0, 0) := hinit.1.2 .cell
  simp [ghostQueue, infNextAt, infGrantedAt, hc]

theorem ghostQueue_enter {n : Nat} {U : Collection (infSignature n)} {s t : Config U}
    (h : InfInv s) (h' : InfInv t) {i : Fin n}
    (hi_none : infTicketAt s i = none)
    (hnxt : infNextAt t = infNextAt s + 1) (hgr : infGrantedAt t = infGrantedAt s)
    (hti : infTicketAt t i = some (infNextAt s))
    (htother : ∀ j, j ≠ i → infTicketAt t j = infTicketAt s j) :
    ghostQueue t = ghostQueue s ++ [i] := by
  have hle : infGrantedAt s ≤ infNextAt s := h.bounds.1
  let m := infNextAt s - infGrantedAt s
  have hdiff : infNextAt t - infGrantedAt t = m + 1 := by omega
  have hsum : infGrantedAt s + m = infNextAt s := by omega
  unfold ghostQueue
  rw [hdiff, hgr, List.range_succ, List.filterMap_append]
  congr 1
  · apply filterMap_congr_mem
    intro k hk
    have hkm : k < m := List.mem_range.mp hk
    have hlt : infGrantedAt s + k < infNextAt s := by omega
    obtain ⟨j, hj⟩ := h.ticketSurjective (infGrantedAt s + k) (Nat.le_add_right _ _) hlt
    have hji : j ≠ i := fun heq => by rw [heq, hi_none] at hj; cases hj
    have hj' : infTicketAt t j = some (infGrantedAt s + k) := by rw [htother j hji]; exact hj
    rw [(ticketHolder_eq_some_iff h' _ j).mpr hj', (ticketHolder_eq_some_iff h _ j).mpr hj]
  · simp only [List.filterMap_cons, List.filterMap_nil, hsum]
    rw [(ticketHolder_eq_some_iff h' _ i).mpr hti]

theorem ghostQueue_reset {n : Nat} {U : Collection (infSignature n)} {s t : Config U}
    (h : InfInv s) (h' : InfInv t) {i : Fin n}
    (hi_gr : infTicketAt s i = some (infGrantedAt s))
    (hnxt : infNextAt t = infNextAt s) (hgr : infGrantedAt t = infGrantedAt s + 1)
    (htother : ∀ j, j ≠ i → infTicketAt t j = infTicketAt s j) :
    ghostQueue t = (ghostQueue s).tail := by
  have hlt : infGrantedAt s < infNextAt s := (h.ticketRange i _ hi_gr).2
  let m := infNextAt s - (infGrantedAt s + 1)
  have hdiff_s : infNextAt s - infGrantedAt s = m + 1 := by omega
  have hdiff_t : infNextAt t - infGrantedAt t = m := by omega
  have hs_eq : ghostQueue s =
      i :: (List.range m).filterMap (fun k => ticketHolder s (infGrantedAt s + (k + 1))) := by
    unfold ghostQueue
    rw [hdiff_s, List.range_succ_eq_map, List.filterMap_cons, Nat.add_zero,
      (ticketHolder_eq_some_iff h _ i).mpr hi_gr, filterMap_map_succ]
  rw [hs_eq, List.tail_cons]
  unfold ghostQueue
  rw [hdiff_t, hgr]
  apply filterMap_congr_mem
  intro k hk
  have hkm : k < m := List.mem_range.mp hk
  have hval : infGrantedAt s + 1 + k = infGrantedAt s + (k + 1) := by omega
  rw [hval]
  have hlt' : infGrantedAt s + (k + 1) < infNextAt s := by omega
  obtain ⟨j, hj⟩ := h.ticketSurjective (infGrantedAt s + (k + 1)) (by omega) hlt'
  have hji : j ≠ i := fun heq => by
    rw [heq, hi_gr] at hj
    have := Option.some.inj hj
    omega
  have hj' : infTicketAt t j = some (infGrantedAt s + (k + 1)) := by rw [htother j hji]; exact hj
  rw [(ticketHolder_eq_some_iff h' _ j).mpr hj', (ticketHolder_eq_some_iff h _ j).mpr hj]

theorem ghostQueue_head_eq_some_iff {n : Nat} {U : Collection (infSignature n)} {s : Config U}
    (h : InfInv s) {i : Fin n} {ti : Nat} (hti : infTicketAt s i = some ti) :
    (ghostQueue s).head? = some i ↔ infTicketAt s i = some (infGrantedAt s) := by
  have hlt : infGrantedAt s < infNextAt s :=
    Nat.lt_of_le_of_lt (h.ticketRange i ti hti).1 (h.ticketRange i ti hti).2
  let m := infNextAt s - infGrantedAt s - 1
  have hdiff : infNextAt s - infGrantedAt s = m + 1 := by omega
  obtain ⟨j, hj⟩ := h.ticketSurjective (infGrantedAt s) (Nat.le_refl _) hlt
  have hhead : (ghostQueue s).head? = some j := by
    unfold ghostQueue
    rw [hdiff, List.range_succ_eq_map, List.filterMap_cons, Nat.add_zero,
      (ticketHolder_eq_some_iff h _ j).mpr hj]
    rfl
  rw [hhead, Option.some.injEq]
  constructor
  · rintro rfl; exact hj
  · intro hi; exact h.ticketInjective j i _ hj hi

theorem ghostQueue_append_head_eq_some_iff {n : Nat} {U : Collection (infSignature n)} {s : Config U}
    (h : InfInv s) {i : Fin n} (hi_none : infTicketAt s i = none) :
    (ghostQueue s ++ [i]).head? = some i ↔ infNextAt s = infGrantedAt s := by
  by_cases heq : infNextAt s = infGrantedAt s
  · have hq : ghostQueue s = [] := by
      unfold ghostQueue
      have : infNextAt s - infGrantedAt s = 0 := by omega
      rw [this]; rfl
    simp [hq, heq]
  · have hlt : infGrantedAt s < infNextAt s := Nat.lt_of_le_of_ne h.bounds.1 (Ne.symm heq)
    let m := infNextAt s - infGrantedAt s - 1
    have hdiff : infNextAt s - infGrantedAt s = m + 1 := by omega
    obtain ⟨j, hj⟩ := h.ticketSurjective (infGrantedAt s) (Nat.le_refl _) hlt
    have hji : j ≠ i := fun h' => by rw [h', hi_none] at hj; cases hj
    have hs_eq : ghostQueue s =
        j :: (List.range m).filterMap (fun k => ticketHolder s (infGrantedAt s + (k + 1))) := by
      unfold ghostQueue
      rw [hdiff, List.range_succ_eq_map, List.filterMap_cons, Nat.add_zero,
        (ticketHolder_eq_some_iff h _ j).mpr hj, filterMap_map_succ]
    simp [hs_eq, hji, heq]

/-- Refinement mapping from an `InfTicketME` configuration to a `QueueME` configuration. -/
noncomputable def toQueueConfig {n : Nat} {U : Collection (infSignature n)}
    (s : Config U) : Config (queueCollection U) :=
  (⟨fun i => toQueuePC (infPcAt s i), fun _ => ghostQueue s⟩, s.2)

theorem toQueueConfig_init {n : Nat} {U : Collection (infSignature n)} {s : Config U}
    (hinit : (closed (infMachine n) U).initial s) :
    (closed (QueueME.machine n) (queueCollection U)).initial (toQueueConfig s) := by
  refine ⟨⟨?_, ?_⟩, hinit.2⟩
  · intro i
    have hp : s.1.proc i = ⟨.rem, none⟩ := hinit.1.1 i
    simp [QueueME.machine, toQueueConfig, infPcAt, hp, toQueuePC]
  · intro x
    cases x
    exact ghostQueue_init hinit

theorem toQueueConfig_step {n : Nat} {U : Collection (infSignature n)} {s t : Config U}
    {a : Label (infSignature n)} (hinv : InfInv s)
    (st : (closed (infMachine n) U).step s a t) :
    (closed (QueueME.machine n) (queueCollection U)).step
      (toQueueConfig s) (queueOfInfLabel a) (toQueueConfig t) := by
  have hinv' : InfInv t := infInv_step hinv st
  rcases a with ⟨i, op⟩
  rcases st with ⟨⟨hpe, hother_proc⟩, hint, hother_user⟩
  have hother_q : ∀ j, j ≠ i → (toQueueConfig t).1.proc j = (toQueueConfig s).1.proc j := by
    intro j hj
    simp [toQueueConfig, infPcAt, hother_proc j hj]
  cases op with
  | internal e => exact nomatch e
  | user e => exact nomatch e
  | port d b =>
    rcases hpe with ⟨hport, hheap⟩
    have hq_eq : (toQueueConfig t).1.heap = (toQueueConfig s).1.heap := by
      funext x
      apply ghostQueue_congr
      · simp [infNextAt, hheap]
      · simp [infGrantedAt, hheap]
      · intro j
        by_cases hj : j = i
        · subst j
          cases d with
          | input =>
            cases b <;> (rw [infTicketAt, hport]; split_ifs <;> rfl)
          | output =>
            cases b <;> (rcases hport with ⟨_, hpi⟩; rw [infTicketAt, hpi]; rfl)
        · simp [infTicketAt, hother_proc j hj]
    cases d with
    | input =>
      cases b with
      | tryEntry =>
        refine ⟨⟨⟨?_, hq_eq⟩, hother_q⟩, hint, hother_user⟩
        change toQueuePC (infPcAt t i) =
          if toQueuePC (infPcAt s i) = .rem then .enter else toQueuePC (infPcAt s i)
        change t.1.proc i = (if (s.1.proc i).pc = .rem then
          { s.1.proc i with pc := .enter } else s.1.proc i) at hport
        simp only [infPcAt, hport]
        by_cases hp : (s.1.proc i).pc = .rem
        · simp [hp, toQueuePC]
        · have hq : toQueuePC (s.1.proc i).pc ≠ .rem := by
            generalize (s.1.proc i).pc = pc at hp ⊢
            cases pc <;> simp_all [toQueuePC]
          simp [hp, hq]
      | release =>
        refine ⟨⟨⟨?_, hq_eq⟩, hother_q⟩, hint, hother_user⟩
        change toQueuePC (infPcAt t i) =
          if toQueuePC (infPcAt s i) = .crit then .reset else toQueuePC (infPcAt s i)
        change t.1.proc i = (if (s.1.proc i).pc = .crit then
          { s.1.proc i with pc := .reset } else s.1.proc i) at hport
        simp only [infPcAt, hport]
        by_cases hp : (s.1.proc i).pc = .crit
        · simp [hp, toQueuePC]
        · have hq : toQueuePC (s.1.proc i).pc ≠ .crit := by
            generalize (s.1.proc i).pc = pc at hp ⊢
            cases pc <;> simp_all [toQueuePC]
          simp [hp, hq]
    | output =>
      cases b with
      | grant =>
        rcases hport with ⟨hlt, hpi⟩
        refine ⟨⟨⟨⟨by simp [toQueueConfig, infPcAt, hlt, toQueuePC],
            by simp [toQueueConfig, infPcAt, hpi, toQueuePC]⟩, hq_eq⟩, hother_q⟩,
          hint, hother_user⟩
      | done =>
        rcases hport with ⟨hle, hpi⟩
        refine ⟨⟨⟨⟨by simp [toQueueConfig, infPcAt, hle, toQueuePC],
            by simp [toQueueConfig, infPcAt, hpi, toQueuePC]⟩, hq_eq⟩, hother_q⟩,
          hint, hother_user⟩
  | access x rmw =>
    cases x
    rcases hpe with ⟨_, hout, _⟩
    cases rmw with
    | enter =>
      rcases hout with ⟨hp, hcell, hpi⟩
      have hi_none : infTicketAt s i = none :=
        (infInv_ticket_none_iff hinv i).mpr (by simp [infPcAt, hp, PC.queued])
      have hq : ghostQueue t = ghostQueue s ++ [i] :=
        ghostQueue_enter hinv hinv' hi_none (by simp [infNextAt, hcell])
          (by simp [infGrantedAt, hcell]) (by simp [infTicketAt, hpi, infNextAt])
          (fun j hj => by simp [infTicketAt, hother_proc j hj])
      have hcond := ghostQueue_append_head_eq_some_iff hinv hi_none
      refine ⟨⟨⟨by simp [toQueueConfig, infPcAt, hp, toQueuePC, QueueME.machine, QueueME.accessReady],
          ⟨by simp [toQueueConfig, infPcAt, hp, toQueuePC], hq, ?_⟩,
          fun y hy => by cases y; exact (hy rfl).elim⟩, hother_q⟩, hint, hother_user⟩
      change toQueuePC (infPcAt t i) =
        if (ghostQueue s ++ [i]).head? = some i then .leaveTry else .test
      simp only [infPcAt, hpi]
      change toQueuePC (if infNextAt s = infGrantedAt s then .leaveTry else .test) = _
      by_cases hc : infNextAt s = infGrantedAt s
      · simp only [ite_eq_left hc, ite_eq_left (hcond.mpr hc)]
        rfl
      · simp only [ite_eq_right hc, ite_eq_right (fun h => hc (hcond.mp h))]
        rfl
    | test =>
      rcases hout with ⟨hp, hcell, hpi⟩
      have hq : ghostQueue t = ghostQueue s :=
        ghostQueue_congr (by simp [infNextAt, hcell]) (by simp [infGrantedAt, hcell]) (fun j => by
          by_cases hj : j = i
          · subst hj; simp [infTicketAt, hpi]
          · simp [infTicketAt, hother_proc j hj])
      have hsome : (infTicketAt s i).isSome :=
        (hinv.ticketSomeIff i).mpr (by simp [infPcAt, hp, PC.queued])
      obtain ⟨ti, hti⟩ := Option.isSome_iff_exists.mp hsome
      have hcond := ghostQueue_head_eq_some_iff hinv hti
      refine ⟨⟨⟨by simp [toQueueConfig, infPcAt, hp, toQueuePC, QueueME.machine, QueueME.accessReady],
          ⟨by simp [toQueueConfig, infPcAt, hp, toQueuePC], hq, ?_⟩,
          fun y hy => by cases y; exact (hy rfl).elim⟩, hother_q⟩, hint, hother_user⟩
      change toQueuePC (infPcAt t i) =
        if (ghostQueue s).head? = some i then .leaveTry else .test
      simp only [infPcAt, hpi]
      change toQueuePC (if infTicketAt s i = some (infGrantedAt s) then .leaveTry else .test) = _
      by_cases hc : infTicketAt s i = some (infGrantedAt s)
      · simp only [ite_eq_left hc, ite_eq_left (hcond.mpr hc)]
        rfl
      · simp only [ite_eq_right hc, ite_eq_right (fun h => hc (hcond.mp h))]
        rfl
    | reset =>
      rcases hout with ⟨hp, hcell, hpi⟩
      have hi_gr : infTicketAt s i = some (infGrantedAt s) :=
        hinv.holdsGranted i (by simp [infPcAt, hp, PC.holds])
      have hq : ghostQueue t = (ghostQueue s).tail :=
        ghostQueue_reset hinv hinv' hi_gr (by simp [infNextAt, hcell])
          (by simp [infGrantedAt, hcell]) (fun j hj => by simp [infTicketAt, hother_proc j hj])
      refine ⟨⟨⟨by simp [toQueueConfig, infPcAt, hp, toQueuePC, QueueME.machine, QueueME.accessReady],
          ⟨by simp [toQueueConfig, infPcAt, hp, toQueuePC], hq,
            by simp [toQueueConfig, infPcAt, hpi, toQueuePC]⟩,
          fun y hy => by cases y; exact (hy rfl).elim⟩, hother_q⟩, hint, hother_user⟩

/-! ### Lockstep Path Conversion from `InfTicketME` to `QueueME` -/

noncomputable def mapToQueueEvents {n : Nat} {U : Collection (infSignature n)}
    (r : InfClosedRun U) :
    Word (Label (QueueME.signature n) × Config (queueCollection U)) where
  get? k := (r.events.get? k).map (fun e => (queueOfInfLabel e.1, toQueueConfig e.2))
  noHoles := by
    intro i j hij hj
    simp only [Option.isSome_map] at hj ⊢
    exact r.events.noHoles hij hj

noncomputable def mapToQueuePath {n : Nat} {U : Collection (infSignature n)}
    (r : InfClosedRun U) : QueueME.ClosedRun (queueCollection U) :=
  ⟨toQueueConfig r.start, mapToQueueEvents r⟩

theorem mapToQueuePath_stateAt {n : Nat} {U : Collection (infSignature n)}
    (r : InfClosedRun U) (k : Nat) :
    (mapToQueuePath r).stateAt k = toQueueConfig (r.stateAt k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases h : r.events.get? k with
    | none => simpa only [Path.stateAt, mapToQueuePath, mapToQueueEvents, h, Option.map_none] using ih
    | some e => simp [Path.stateAt, mapToQueuePath, mapToQueueEvents, h]

theorem mapToQueuePath_isExecution {n : Nat} {U : Collection (infSignature n)}
    {r : InfClosedRun U} (run : r.IsExecution (closed (infMachine n) U)) :
    (mapToQueuePath r).IsExecution (closed (QueueME.machine n) (queueCollection U)) := by
  refine ⟨toQueueConfig_init run.1, ?_⟩
  intro k a_q t_q hk
  simp only [mapToQueuePath, mapToQueueEvents, Option.map_eq_some_iff] at hk
  rcases hk with ⟨⟨a, t⟩, he, heq⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  rw [mapToQueuePath_stateAt]
  exact toQueueConfig_step (infPath_inv run k) (run.2 k a t he)

theorem mapToQueuePath_at {n : Nat} {U : Collection (infSignature n)}
    (r : InfClosedRun U) (k : Nat) (i : Fin n) :
    At (mapToQueuePath r) k i = At r k i := by
  simp [At, regionAt, mapToQueuePath_stateAt, toQueueConfig, queueCollection]

theorem mapToQueuePath_replyAt_iff {n : Nat} {U : Collection (infSignature n)}
    (r : InfClosedRun U) (k : Nat) (i : Fin n) (b : Reply) :
    ReplyAt (mapToQueuePath r) k i b ↔ ReplyAt r k i b := by
  constructor
  · rintro ⟨t_q, hk⟩
    simp only [mapToQueuePath, mapToQueueEvents, Option.map_eq_some_iff] at hk
    rcases hk with ⟨⟨⟨j, op⟩, t⟩, he, heq⟩
    obtain ⟨ha, _⟩ := Prod.mk.inj heq
    have hji : j = i := congrArg Sigma.fst ha
    subst j
    have hop : queueOfInfOp op = .port .output b := by
      change Sigma.mk i (queueOfInfOp op) = Sigma.mk i (.port .output b) at ha
      exact eq_of_heq (Sigma.mk.inj ha).2
    rw [queueOfInfOp_eq_port_output_iff] at hop
    subst hop
    exact ⟨t, he⟩
  · rintro ⟨t, hk⟩
    exact ⟨toQueueConfig t, by simp [mapToQueuePath, mapToQueueEvents, hk, queueOfInfLabel, queueOfInfOp]⟩

theorem mapToQueuePath_emits_iff {n : Nat} {U : Collection (infSignature n)}
    (r : InfClosedRun U) (k : Nat) (b : Reply) :
    Emits (mapToQueuePath r) k b ↔ Emits r k b := by
  constructor
  · rintro ⟨i, t, hk⟩
    obtain ⟨t', ht'⟩ := (mapToQueuePath_replyAt_iff r k i b).mp ⟨t, hk⟩
    exact ⟨i, t', ht'⟩
  · rintro ⟨i, t, hk⟩
    obtain ⟨t', ht'⟩ := (mapToQueuePath_replyAt_iff r k i b).mpr ⟨t, hk⟩
    exact ⟨i, t', ht'⟩

theorem mapToQueuePath_enqueueAt_iff {n : Nat} {U : Collection (infSignature n)}
    (r : InfClosedRun U) (k : Nat) (i : Fin n) :
    QueueME.EnqueueAt (mapToQueuePath r) k i ↔ InfEnqueueAt r k i := by
  constructor
  · rintro ⟨t_q, hk⟩
    simp only [mapToQueuePath, mapToQueueEvents, Option.map_eq_some_iff] at hk
    rcases hk with ⟨⟨⟨j, op⟩, t⟩, he, heq⟩
    obtain ⟨ha, _⟩ := Prod.mk.inj heq
    have hji : j = i := congrArg Sigma.fst ha
    subst j
    cases op with
    | port d b => simp [queueOfInfLabel, queueOfInfOp] at ha
    | internal e => exact nomatch e
    | user e => exact nomatch e
    | access x rmw =>
      cases x
      cases rmw with
      | enter => exact ⟨t, he⟩
      | test => simp [queueOfInfLabel, queueOfInfOp, toQueueRMW] at ha
      | reset => simp [queueOfInfLabel, queueOfInfOp, toQueueRMW] at ha
  · rintro ⟨t, hk⟩
    exact ⟨toQueueConfig t, by
      simp [mapToQueuePath, mapToQueueEvents, hk, queueOfInfLabel, queueOfInfOp, toQueueRMW]⟩

theorem mapToQueuePath_enabled_iff {n : Nat} {U : Collection (infSignature n)}
    (s : Config U) (i : Fin n) :
    Enabled (QueueME.machine n) (queueCollection U) (toQueueConfig s) i ↔
      Enabled (infMachine n) U s i := by
  rw [QueueME.enabled_iff_active, inf_enabled_iff_active]
  simp [QueueME.pcAt, toQueueConfig, toQueuePC_region]

theorem mapToQueuePath_processFair {n : Nat} {U : Collection (infSignature n)}
    {r : InfClosedRun U} (pfair : InfProcessFair r) :
    QueueME.ProcessFair (mapToQueuePath r) := by
  intro i k on
  have on_inf : ∀ l ≥ k, Enabled (infMachine n) U (r.stateAt l) i := fun l hl => by
    have := on l hl
    rw [mapToQueuePath_stateAt] at this
    exact (mapToQueuePath_enabled_iff (r.stateAt l) i).mp this
  obtain ⟨l, hlk, op, t, hown, he⟩ := pfair i k on_inf
  exact ⟨l, hlk, queueOfInfOp op, toQueueConfig t,
    by rw [processOp_queueOfInfOp]; exact hown,
    by simp [mapToQueuePath, mapToQueueEvents, he, queueOfInfLabel]⟩

/-! ### Finite Reachability Transfer via `Path.ofList` -/

theorem ofList_append_stateAt_last {S Act : Type} (z : S) (xs : List (Act × S)) (a : Act) (t : S) :
    (Path.ofList z (xs ++ [(a, t)])).stateAt (xs.length + 1) = t := by
  induction xs generalizing z with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append, List.length_cons, Path.stateAt_cons]
    exact ih x.2

theorem ofList_append_legal {S Act : Type} {A : Automaton S Act}
    {z : S} {xs : List (Act × S)} {a : Act} {t : S}
    (hlegal : (Path.ofList z xs).Legal A)
    (hstep : A.step ((Path.ofList z xs).stateAt xs.length) a t) :
    (Path.ofList z (xs ++ [(a, t)])).Legal A := by
  induction xs generalizing z with
  | nil =>
    intro k b u hk
    cases k with
    | zero =>
      change ([(a, t)])[0]? = some (b, u) at hk
      simp at hk
      obtain ⟨rfl, rfl⟩ := hk
      exact hstep
    | succ k =>
      change ([(a, t)])[k + 1]? = some (b, u) at hk
      simp at hk
  | cons x xs ih =>
    intro k b u hk
    cases k with
    | zero =>
      change (x :: (xs ++ [(a, t)]))[0]? = some (b, u) at hk
      simp at hk
      subst hk
      exact hlegal 0 b u rfl
    | succ k =>
      rw [List.cons_append, Path.stateAt_cons]
      apply ih (z := x.2)
      · intro m c v hm
        rw [← Path.stateAt_cons z x.1 x.2 xs m]
        exact hlegal (m + 1) c v hm
      · rw [← Path.stateAt_cons z x.1 x.2 xs xs.length]
        exact hstep
      · exact hk

private def HasMatchedInfList {n : Nat} (hn : 0 < n) {U : Collection (signature n)}
    (s_fin : Config U) : Prop :=
  ∃ (z : Config (infCollection U))
    (xs : List (Label (infSignature n) × Config (infCollection U))),
    (Path.ofList z xs).IsExecution (closed (infMachine n) (infCollection U)) ∧
    SimRel hn ((Path.ofList z xs).stateAt xs.length) s_fin

private theorem hasMatchedInfList_init {n : Nat} (hn : 0 < n) {U : Collection (signature n)}
    {s_fin : Config U} (hinit : (closed (machine n hn) U).initial s_fin) :
    HasMatchedInfList hn s_fin := by
  obtain ⟨hi, hsim⟩ := sim_init_fin_to_inf hn hinit
  refine ⟨initInfState s_fin, [], ⟨hi, ?_⟩, hsim⟩
  intro k a t hk
  change ([])[k]? = some (a, t) at hk
  simp at hk

private theorem hasMatchedInfList_step {n : Nat} (hn : 0 < n) {U : Collection (signature n)}
    {s_fin t_fin : Config U} {a : Label (signature n)}
    (hs : HasMatchedInfList hn s_fin)
    (st : (closed (machine n hn) U).step s_fin a t_fin) :
    HasMatchedInfList hn t_fin := by
  rcases hs with ⟨z, xs, run, hsim⟩
  have hinv : InfInv ((Path.ofList z xs).stateAt xs.length) := infPath_inv run xs.length
  obtain ⟨st_inf, hsim'⟩ := sim_step_fin_to_inf hn hinv hsim st
  refine ⟨z, xs ++ [(infOfFinLabel a, stepInfState ((Path.ofList z xs).stateAt xs.length) a t_fin)],
    ⟨run.1, ofList_append_legal run.2 st_inf⟩, ?_⟩
  rw [List.length_append, List.length_singleton, ofList_append_stateAt_last]
  exact hsim'

/-- Every reachable finite `TicketME` configuration is matched by a reachable `InfTicketME`
configuration (which satisfies Lemma 10.45) and a reachable `QueueME` configuration. -/
theorem reachable_fin_to_inf_and_queue {n : Nat} (hn : 0 < n) {U : Collection (signature n)}
    {s_fin : Config U} (reach : Reachable (machine n hn) U s_fin) :
    ∃ s_inf : Config (infCollection U),
      InfInv s_inf ∧ SimRel hn s_inf s_fin ∧
      Reachable (infMachine n) (infCollection U) s_inf ∧
      Reachable (QueueME.machine n) (queueCollection (infCollection U)) (toQueueConfig s_inf) := by
  have hm : HasMatchedInfList hn s_fin :=
    Automaton.isInvariant_of_step
      (fun _ h => hasMatchedInfList_init hn h)
      (fun _ hs st => hasMatchedInfList_step hn hs st)
      s_fin reach
  rcases hm with ⟨z, xs, run, hsim⟩
  let s_inf := (Path.ofList z xs).stateAt xs.length
  have hreach_inf : Reachable (infMachine n) (infCollection U) s_inf := run.reachable_at xs.length
  have hinv : InfInv s_inf := lemma_10_45 hreach_inf
  have run_q := mapToQueuePath_isExecution run
  have hreach_q : Reachable (QueueME.machine n) (queueCollection (infCollection U))
      (toQueueConfig s_inf) := by
    rw [← mapToQueuePath_stateAt (Path.ofList z xs) xs.length]
    exact run_q.reachable_at xs.length
  exact ⟨s_inf, hinv, hsim, hreach_inf, hreach_q⟩

end DistributedAlgorithms.MutualExclusion.TicketME
