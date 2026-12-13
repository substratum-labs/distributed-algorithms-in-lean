import DistributedAlgorithms.IOA.AsyncABDClientHistory
import DistributedAlgorithms.SharedMemory.AtomicSubstitution.Fairness

/-! A port alternates between user control, local system work and waiting for
a single register reply. Register replicas continue serving other ports while
the local client waits. -/

namespace DistributedAlgorithms.IOA.AsyncTurnClient

open DistributedAlgorithms.SharedMemoryVsNetworks.ABDSWMR

variable {n : Nat} {Addr Val Local User Decision : Type}

/-- Atomic shared-memory commands of a system process. -/
inductive Command (Addr Val Local Decision : Type)
  | read (address : Addr) (resume : Val → Local)
  | write (address : Addr) (value : Val) (resume : Local)
  | localStep (next : Local)
  | decide (value : Decision) (next : Local)

/-- At any live port either the user can supply an input or the system has a
command. A well-formed single-writer client writes only registers it owns. -/
structure Client (n : Nat) (Addr Val Local User Decision : Type) where
  initial : Fin n → Local
  userStep : Fin n → Local → User → Option Local
  command : Fin n → Local → Option (Command Addr Val Local Decision)
  writer : Addr → Fin n
  exclusive : ∀ i s a t, userStep i s a = some t → command i s = none
  ownWrites : ∀ i s x v t, command i s = some (.write x v t) → writer x = i

/-- A read or write stores its continuation until the reply is taken. -/
inductive Waiting (Val Local : Type)
  | read (resume : Val → Local)
  | write (value : Val) (resume : Local)

def Waiting.input : Waiting Val Local → RegInput Val
  | .read _ => .read
  | .write value _ => .write value

inductive Phase (Addr Val Local : Type)
  | ready (state : Local)
  | waiting (saved : Local) (address : Addr) (continuation : Waiting Val Local)
  | stopped

inductive Action (Addr Val User Decision : Type)
  | user (event : User)
  | invoke (address : Addr) (input : RegInput Val)
  | reply (address : Addr) (output : RegOutput Val)
  | localStep
  | decide (value : Decision)
  | stop

/-- The locally controlled step is determined by the ready client's command. -/
def nextAction (P : Client n Addr Val Local User Decision) (i : Fin n) :
    Phase Addr Val Local → Option (Action Addr Val User Decision × Phase Addr Val Local)
  | .ready s =>
    (P.command i s).map fun
      | .read x resume => (.invoke x .read, .waiting s x (.read resume))
      | .write x v resume => (.invoke x (.write v), .waiting s x (.write v resume))
      | .localStep t => (.localStep, .ready t)
      | .decide v t => (.decide v, .ready t)
  | .waiting .. | .stopped => none

/-- An unrelated register reply cannot resume a suspended client. -/
def takeReply [DecidableEq Addr] :
    Phase Addr Val Local → Addr → RegOutput Val → Option (Phase Addr Val Local)
  | .waiting _ x (.read resume), y, .value v =>
      if x = y then some (.ready (resume v)) else none
  | .waiting _ x (.write _ resume), y, .ack =>
      if x = y then some (.ready resume) else none
  | _, _, _ => none

def takeUser (P : Client n Addr Val Local User Decision) (i : Fin n) :
    Phase Addr Val Local → User → Option (Phase Addr Val Local)
  | .ready s, a => (P.userStep i s a).map Phase.ready
  | .waiting .., _ | .stopped, _ => none

theorem awaiting_no_command (P : Client n Addr Val Local User Decision) (i : Fin n)
    (s : Local) (x : Addr) (k : Waiting Val Local) :
    nextAction P i (.waiting s x k) = none ∧ ∀ a, takeUser P i (.waiting s x k) a = none :=
  ⟨rfl, fun _ => rfl⟩

theorem user_excludes_command (P : Client n Addr Val Local User Decision) (i : Fin n)
    {p q : Phase Addr Val Local} {a : User} (step : takeUser P i p a = some q) :
    nextAction P i p = none := by
  cases p with
  | ready s =>
    obtain ⟨t, ht, _⟩ := Option.map_eq_some_iff.mp step
    simp [nextAction, P.exclusive i s a t ht]
  | waiting | stopped => cases step

section RegisterBank

open DistributedAlgorithms.IOA

/-- The register address distinguishes the FIFO traffic of different cells.
A physical stop affects the client and every register replica at that port. -/
inductive Event (n : Nat) (Addr Val User Decision : Type)
  | client (port : Fin n) (action : Action Addr Val User Decision)
  | send (address : Addr) (edge : Fin n × Fin n) (message : SWMRMsg Val)
  | receive (address : Addr) (edge : Fin n × Fin n) (message : SWMRMsg Val)

structure State (n : Nat) (Addr Val Local : Type) where
  client : Fin n → Phase Addr Val Local
  register : Addr → ABDConfig n Val

def Action.step [DecidableEq Addr] (P : Client n Addr Val Local User Decision)
    (i : Fin n) (s : Phase Addr Val Local) (a : Action Addr Val User Decision)
    (t : Phase Addr Val Local) : Prop :=
  match a with
  | .user u => takeUser P i s u = some t
  | .reply x out => takeReply s x out = some t
  | .stop => t = .stopped
  | .invoke .. | .localStep | .decide .. => nextAction P i s = some (a, t)

/-- A bank projection drops unrelated traffic and local user actions.
Stops are shared by all of the projected registers. -/
def registerAction [DecidableEq Addr] (x : Addr) :
    Event n Addr Val User Decision → Option (ABDAct n Val)
  | .client i (.invoke y inp) => if x = y then some (.invoke i inp) else none
  | .client i (.reply y out) => if x = y then some (.respond i out) else none
  | .client i .stop => some (.stop i)
  | .send y edge msg => if x = y then some (.send edge msg) else none
  | .receive y edge msg => if x = y then some (.receive edge msg) else none
  | _ => none

def Initial (P : Client n Addr Val Local User Decision) (value : Addr → Val)
    (s : State n Addr Val Local) : Prop :=
  (∀ i, s.client i = .ready (P.initial i)) ∧
    ∀ x, (network (value x) (P.writer x)).initial (s.register x)

/-- An actual transition of the local wrapper and the addressed FIFO
register. Replicas can send and receive independently of the local client. -/
def Step [DecidableEq Addr] (P : Client n Addr Val Local User Decision) (value : Addr → Val)
    (s : State n Addr Val Local) (a : Event n Addr Val User Decision)
    (t : State n Addr Val Local) : Prop :=
  (match a with
    | .client i command =>
      command.step P i (s.client i) (t.client i) ∧
        ∀ j, j ≠ i → t.client j = s.client j
    | .send .. | .receive .. => t.client = s.client) ∧
  (∀ x, match registerAction x a with
    | none => t.register x = s.register x
    | some command =>
      (network (value x) (P.writer x)).step (s.register x) command (t.register x)) ∧
  match a with
  | .client i (.invoke x inp) =>
      (node (s.register x) i).phase = .idle ∧
      (node (s.register x) i).stopped = false ∧
      (∀ v, inp = .write v → i = P.writer x)
  | _ => True

theorem projected_step [DecidableEq Addr]
    {P : Client n Addr Val Local User Decision} {value : Addr → Val}
    {s t : State n Addr Val Local} {a : Event n Addr Val User Decision}
    (h : Step P value s a t) {x : Addr} {command : ABDAct n Val}
    (hit : registerAction x a = some command) :
    (network (value x) (P.writer x)).step (s.register x) command (t.register x) := by
  simpa only [hit] using h.2.1 x

theorem projected_idle [DecidableEq Addr]
    {P : Client n Addr Val Local User Decision} {value : Addr → Val}
    {s t : State n Addr Val Local} {a : Event n Addr Val User Decision}
    (h : Step P value s a t) {x : Addr} (miss : registerAction x a = none) :
    t.register x = s.register x := by
  simpa only [miss] using h.2.1 x

theorem awaiting_rejects_other_reply [DecidableEq Addr]
    {x y : Addr} (h : x ≠ y) (s : Local) (k : Waiting Val Local) (out : RegOutput Val) :
    takeReply (.waiting s x k) y out = none := by
  cases k <;> cases out <;> simp [takeReply, h]

open DistributedAlgorithms.SharedMemory.AtomicSubstitution
  (sparseTransitionPath sparseTransitionPath_stateAt eventual_at_covering_clock)

variable [DecidableEq Addr]

/-- A common clock can have idle ticks. Each cell's real execution omits ticks
at which that cell takes no step. -/
structure Run (P : Client n Addr Val Local User Decision) (value : Addr → Val) where
  state : Nat → State n Addr Val Local
  emit : Nat → Option (Event n Addr Val User Decision)
  initial : Initial P value (state 0)
  idle : ∀ j, emit j = none → state (j + 1) = state j
  valid : ∀ j a, emit j = some a → Step P value (state j) a (state (j + 1))

variable {P : Client n Addr Val Local User Decision} {value : Addr → Val}

def Run.registerEmit (r : Run P value) (x : Addr) (j : Nat) : Option (ABDAct n Val) :=
  (r.emit j).bind (registerAction x)

def Run.registerRank (r : Run P value) (x : Addr) : Nat → Nat :=
  Word.rank (fun j => (r.registerEmit x j).isSome)

private theorem Run.registerIdle (r : Run P value) (x : Addr) (j : Nat)
    (h : r.registerEmit x j = none) :
    (r.state (j + 1)).register x = (r.state j).register x := by
  cases event : r.emit j with
  | none => exact congrArg (fun s => s.register x) (r.idle j event)
  | some a => exact projected_idle (r.valid j a event) (by simpa [Run.registerEmit, event] using h)

noncomputable def Run.registerPath (r : Run P value) (x : Addr) :
    Path (ABDConfig n Val) (ABDAct n Val) :=
  sparseTransitionPath (fun j => (r.state j).register x) (r.registerEmit x)

theorem Run.registerStateAt (r : Run P value) (x : Addr) (j : Nat) :
    (r.registerPath x).stateAt (r.registerRank x j) = (r.state j).register x :=
  sparseTransitionPath_stateAt _ _ (r.registerIdle x) j

theorem Run.registerOccurrence (r : Run P value) (x : Addr) {j a}
    (hit : r.registerEmit x j = some a) :
    (r.registerPath x).events.get? (r.registerRank x j) =
      some (a, (r.state (j + 1)).register x) := by
  let w := Word.ofStream fun k =>
    (r.registerEmit x k).map fun command => (command, (r.state (k + 1)).register x)
  have rankEq : w.count id j = r.registerRank x j := by
    unfold Word.count Run.registerRank
    congr 1
    funext k
    simp [w, Word.ofStream]
  rw [← rankEq]
  change (w.filterMap id).get? _ = _
  exact Word.filterMap_at_count w id (by simp [w, Word.ofStream, hit])

theorem Run.registerOccurrence_origin (r : Run P value) (x : Addr) {k a s}
    (hit : (r.registerPath x).events.get? k = some (a, s)) :
    ∃ j, r.registerRank x j = k ∧ r.registerEmit x j = some a ∧
      (r.state (j + 1)).register x = s := by
  let w := Word.ofStream fun j =>
    (r.registerEmit x j).map fun command => (command, (r.state (j + 1)).register x)
  change (w.filterMap id).get? k = some (a, s) at hit
  obtain ⟨j, rank, preimage⟩ := (Word.filterMap_get?_iff w id k _).mp hit
  refine ⟨j, ?_, ?_⟩
  · have rankEq : w.count id j = r.registerRank x j := by
      unfold Word.count Run.registerRank
      congr 1
      funext m
      simp [w, Word.ofStream]
    exact rankEq.symm.trans rank
  · simpa [w, Word.ofStream, Option.map_eq_some_iff] using preimage

theorem Run.registerExecution (r : Run P value) (x : Addr) :
    (r.registerPath x).IsExecution (network (value x) (P.writer x)) := by
  refine ⟨r.initial.2 x, ?_⟩
  intro k a s occurred
  obtain ⟨j, rfl, hit, rfl⟩ := r.registerOccurrence_origin x occurred
  rw [r.registerStateAt]
  obtain ⟨full, he, projection⟩ := Option.bind_eq_some_iff.mp hit
  exact projected_step (r.valid j full he) projection

theorem Run.registerWellFormed (r : Run P value) (x : Addr) :
    SWMRWellFormedClient (P.writer x) (r.registerPath x) := by
  intro k i inp s occurred
  obtain ⟨j, rfl, hit, _⟩ := r.registerOccurrence_origin x occurred
  rw [r.registerStateAt]
  obtain ⟨full, he, projection⟩ := Option.bind_eq_some_iff.mp hit
  have valid := (r.valid j full he).2.2
  cases full with
  | client p event =>
    cases event with
    | invoke address input =>
      by_cases h : x = address
      · subst address
        simp [registerAction] at projection
        obtain ⟨rfl, rfl⟩ := projection
        exact valid
      · simp [registerAction, h] at projection
    | reply address input => by_cases h : x = address <;> simp [registerAction, h] at projection
    | user | localStep | decide | stop => simp [registerAction] at projection
  | send address edge msg | receive address edge msg =>
    by_cases h : x = address <;> simp [registerAction, h] at projection

theorem Run.registerRank_mono (r : Run P value) (x : Addr) :
    Monotone (r.registerRank x) :=
  fun _ _ le => Word.rank_mono _ le

theorem Run.registerRank_step (r : Run P value) (x : Addr) {j a}
    (hit : r.registerEmit x j = some a) :
    r.registerRank x (j + 1) = r.registerRank x j + 1 := by
  simp [Run.registerRank, Word.rank, hit]

/-- On the common clock each register task has the usual weak fairness
condition. The condition refers to the concrete enabled ABD tasks. -/
def Run.RegisterFair (r : Run P value) : Prop :=
  ∀ x (c : (tasks (value x) (P.writer x)).Task),
    UnboundedlyOften (fun j => ∃ a, r.registerEmit x j = some a ∧
      (tasks (value x) (P.writer x)).member c a) ∨
    UnboundedlyOften (fun j => ¬ (tasks (value x) (P.writer x)).Enabled c
      ((r.state j).register x))

theorem Run.fairRegisterExecution (r : Run P value) (fair : r.RegisterFair) (x : Addr) :
    (r.registerPath x).IsFairExecution (tasks (value x) (P.writer x)) := by
  refine ⟨r.registerExecution x, ?_⟩
  let part := tasks (value x) (P.writer x)
  intro c
  rcases fair x c with occurs | disabled
  · left
    have reaches (k : Nat) : ∃ j, k ≤ r.registerRank x j := by
      induction k with
      | zero => exact ⟨0, Nat.zero_le _⟩
      | succ k ih =>
        obtain ⟨j, hj⟩ := ih
        obtain ⟨m, jm, a, hit, _⟩ := occurs j
        refine ⟨m + 1, ?_⟩
        rw [r.registerRank_step x hit]
        exact Nat.succ_le_succ (hj.trans (r.registerRank_mono x jm))
    intro k
    obtain ⟨j, hj⟩ := reaches k
    obtain ⟨m, jm, a, hit, member⟩ := occurs j
    exact ⟨r.registerRank x m, hj.trans (r.registerRank_mono x jm), a, _,
      r.registerOccurrence x hit, member⟩
  · right
    unfold UnboundedlyOften
    by_contra! absent
    obtain ⟨bound, always⟩ := absent
    have covering k (hit : ((r.registerPath x).events.get? k).isSome) :
        ∃ j, k < r.registerRank x j := by
      obtain ⟨⟨a, s⟩, present⟩ := Option.isSome_iff_exists.mp hit
      obtain ⟨j, rank, exactHit, _⟩ := r.registerOccurrence_origin x present
      exact ⟨j + 1, by rw [r.registerRank_step x exactHit, rank]; omega⟩
    obtain ⟨begin, henabled⟩ := eventual_at_covering_clock _ _ (r.registerRank_mono x)
      covering (part.Enabled c) (bound := bound) always
    obtain ⟨j, hj, off⟩ := disabled begin
    exact off (r.registerStateAt x j ▸ henabled j hj)

theorem registerAction_reply {x : Addr} {i : Fin n} {out : RegOutput Val}
    {e : Event n Addr Val User Decision} (reply : registerAction x e = some (.respond i out)) :
    e = .client i (.reply x out) := by
  cases e with
  | client p a =>
    cases a with
    | invoke y inp => by_cases h : x = y <;> simp [registerAction, h] at reply
    | reply y result =>
      by_cases h : x = y
      · subst y
        simp [registerAction] at reply
        obtain ⟨rfl, rfl⟩ := reply
        rfl
      · simp [registerAction, h] at reply
    | user | localStep | decide | stop => simp [registerAction] at reply
  | send y edge msg | receive y edge msg =>
    by_cases h : x = y <;> simp [registerAction, h] at reply

private theorem registerAction_stop {x : Addr} {i : Fin n}
    {e : Event n Addr Val User Decision} (stop : registerAction x e = some (.stop i)) :
    e = .client i .stop := by
  cases e with
  | client p a =>
    cases a with
    | invoke y inp | reply y inp => by_cases h : x = y <;> simp [registerAction, h] at stop
    | stop => simpa [registerAction] using stop
    | user | localStep | decide => simp [registerAction] at stop
  | send y edge msg | receive y edge msg =>
    by_cases h : x = y <;> simp [registerAction, h] at stop

theorem Run.registerCallCompletes (r : Run P value) (fair : r.RegisterFair)
    {failed : Finset (Fin n)} {f : Nat} (bound : failed.card ≤ f) (majority : 2 * f < n)
    (stops : ∀ j i, r.emit j = some (.client i .stop) → i ∈ failed)
    {x : Addr} {i : Fin n} {k : Nat} {inp : RegInput Val}
    (correct : i ∉ failed) (call : r.emit k = some (.client i (.invoke x inp))) :
    ∃ j > k, ∃ out, r.emit j = some (.client i (.reply x out)) ∧
      (node ((r.state j).register x) i).opSeq = (node ((r.state k).register x) i).opSeq := by
  have hit : r.registerEmit x k = some (.invoke i inp) := by
    simp [Run.registerEmit, call, registerAction]
  have contains q p s (stopped : (r.registerPath x).events.get? q = some (.stop p, s)) :
      p ∈ failed := by
    obtain ⟨j, _, found, _⟩ := r.registerOccurrence_origin x stopped
    obtain ⟨a, he, projection⟩ := Option.bind_eq_some_iff.mp found
    exact stops j p (registerAction_stop projection ▸ he)
  obtain ⟨q, after, out, cfg, reply, sameId⟩ := abd_swmr_client_progress
    (r.fairRegisterExecution fair x) (r.registerWellFormed x) bound majority contains correct
    (r.registerOccurrence x hit)
  obtain ⟨j, rank, found, _⟩ := r.registerOccurrence_origin x reply
  obtain ⟨a, he, projection⟩ := Option.bind_eq_some_iff.mp found
  have later : k < j := by
    by_contra! h
    exact (not_lt_of_ge (rank ▸ r.registerRank_mono x h)) after
  refine ⟨j, later, out, registerAction_reply projection ▸ he, ?_⟩
  rwa [← rank, r.registerStateAt, r.registerStateAt] at sameId

def Run.portEmit (r : Run P value) (i : Fin n) (j : Nat) :
    Option (Action Addr Val User Decision) :=
  match r.emit j with
  | some (.client p a) => if i = p then some a else none
  | _ => none

theorem Run.portEmit_eq_some (r : Run P value) (i : Fin n) (j : Nat)
    (a : Action Addr Val User Decision) :
    r.portEmit i j = some a ↔ r.emit j = some (.client i a) := by
  unfold Run.portEmit
  split
  next p command hit =>
    by_cases same : i = p
    · subst p
      simp [hit]
    · simp [hit, same, Ne.symm same]
  next miss =>
    constructor
    · simp
    · intro hit
      exact (miss i a hit).elim

private theorem Run.portIdle (r : Run P value) (i : Fin n) (j : Nat)
    (quiet : r.portEmit i j = none) :
    (r.state (j + 1)).client i = (r.state j).client i := by
  cases event : r.emit j with
  | none => exact congrArg (fun s => s.client i) (r.idle j event)
  | some a =>
    have step := (r.valid j a event).1
    cases a with
    | client p a =>
      have other : i ≠ p := by
        intro same
        subst p
        simp [Run.portEmit, event] at quiet
      exact step.2 i other
    | send | receive => exact congrFun step i

theorem Run.portStep (r : Run P value) (i : Fin n) (j : Nat)
    {a : Action Addr Val User Decision} (hit : r.portEmit i j = some a) :
    a.step P i ((r.state j).client i) ((r.state (j + 1)).client i) :=
  (r.valid j _ ((r.portEmit_eq_some i j a).mp hit)).1.1

private theorem Action.step_waiting
    {i : Fin n} {s : Phase Addr Val Local} {saved : Local} {x : Addr} {k : Waiting Val Local}
    {a : Action Addr Val User Decision} (h : a.step P i s (.waiting saved x k)) :
    s = .ready saved ∧ a = .invoke x k.input := by
  cases s with
  | ready state =>
    cases a with
    | user u => simp [Action.step, takeUser, Option.map_eq_some_iff] at h
    | reply y out => simp [Action.step, takeReply] at h
    | stop => simp [Action.step] at h
    | invoke y inp =>
      cases command : P.command i state <;> simp [Action.step, nextAction, command] at h
      rename_i c
      cases c <;> simp at h
      all_goals
        obtain ⟨⟨hy, hinput⟩, hstate, hx, hkind⟩ := h
        subst k
        exact ⟨congrArg Phase.ready hstate, by rw [← hinput, ← hy, hx]; rfl⟩
    | localStep | decide =>
      cases command : P.command i state <;> simp [Action.step, nextAction, command] at h
      rename_i c
      cases c <;> simp at h
  | waiting _ y l =>
    cases a with
    | reply address out =>
      cases l <;> cases out <;> simp [Action.step, takeReply] at h
    | user | stop | invoke | localStep | decide => simp [Action.step, takeUser, nextAction] at h
  | stopped =>
    cases a <;> simp [Action.step, takeUser, takeReply, nextAction] at h

theorem Run.waitingOrigin (r : Run P value) {i : Fin n} {s : Local} {x : Addr}
    {k : Waiting Val Local} {m : Nat}
    (waiting : (r.state m).client i = .waiting s x k) :
    ∃ j < m, ∃ inp, r.portEmit i j = some (.invoke x inp) ∧
      ∀ t, j < t → t < m → r.portEmit i t = none := by
  induction m with
  | zero => rw [r.initial.1 i] at waiting; cases waiting
  | succ m ih =>
    cases event : r.portEmit i m with
    | none =>
      obtain ⟨j, hj, inp, hit, quiet⟩ := ih ((r.portIdle i m event).symm.trans waiting)
      refine ⟨j, by omega, inp, hit, ?_⟩
      intro t after before
      by_cases last : t = m
      · exact last.symm ▸ event
      · exact quiet t after (by omega)
    | some a =>
      have step := r.portStep i m event
      rw [waiting] at step
      obtain ⟨_, rfl⟩ := Action.step_waiting step
      exact ⟨m, Nat.lt_succ_self _, _, event, fun t lo hi => by omega⟩

theorem Run.waitingCommand (r : Run P value) {i : Fin n} {s : Local}
    {x : Addr} {k : Waiting Val Local} {m : Nat}
    (waiting : (r.state m).client i = .waiting s x k) :
    nextAction P i (.ready s) = some (.invoke x k.input, .waiting s x k) := by
  induction m with
  | zero => rw [r.initial.1 i] at waiting; cases waiting
  | succ m ih =>
    cases event : r.portEmit i m with
    | none => exact ih ((r.portIdle i m event).symm.trans waiting)
    | some a =>
      have step := r.portStep i m event
      rw [waiting] at step
      obtain ⟨before, rfl⟩ := Action.step_waiting step
      simpa only [Action.step, before] using step

def Action.system : Action Addr Val User Decision → Prop
  | .invoke .. | .localStep | .decide .. => True
  | _ => False

/-- Weak fairness of each port's client task, independently of the replica
and FIFO tasks that serve outstanding registers. -/
def Run.ClientFair (r : Run P value) : Prop :=
  ∀ i, UnboundedlyOften (fun j => ∃ a, r.portEmit i j = some a ∧ a.system) ∨
    UnboundedlyOften (fun j => nextAction P i ((r.state j).client i) = none)

theorem Run.waitingResolves (r : Run P value) (fair : r.RegisterFair)
    {failed : Finset (Fin n)} {f : Nat} (bound : failed.card ≤ f) (majority : 2 * f < n)
    (stops : ∀ j i, r.emit j = some (.client i .stop) → i ∈ failed)
    {i : Fin n} (correct : i ∉ failed) {s : Local} {x : Addr} {k : Waiting Val Local} {m : Nat}
    (waiting : (r.state m).client i = .waiting s x k) :
    ∃ j ≥ m, ∃ out, r.portEmit i j = some (.reply x out) := by
  obtain ⟨call, before, inp, hit, quiet⟩ := r.waitingOrigin waiting
  obtain ⟨j, after, out, reply, _⟩ := r.registerCallCompletes fair bound majority stops correct
    ((r.portEmit_eq_some i call _).mp hit)
  have atPort := (r.portEmit_eq_some i j _).mpr reply
  have later : m ≤ j := by
    by_contra! early
    rw [quiet j after early] at atPort
    contradiction
  exact ⟨j, later, out, atPort⟩

private theorem Action.step_keeps_ready {i : Fin n} {s : Local} {t : Phase Addr Val Local}
    {a : Action Addr Val User Decision} (h : a.step P i (.ready s) t)
    (ready : nextAction P i (.ready s) ≠ none) (nonsystem : ¬ a.system)
    (notstopping : a ≠ .stop) : t = .ready s := by
  cases a with
  | user u => exact (ready (user_excludes_command P i h)).elim
  | reply address out => simp [Action.step, takeReply] at h
  | invoke | localStep | decide => exact (nonsystem trivial).elim
  | stop => exact (notstopping rfl).elim

theorem Run.enabledCommandActs (r : Run P value) (fair : r.ClientFair)
    {i : Fin n} (nostop : ∀ j, r.emit j ≠ some (.client i .stop))
    {m : Nat} {s : Local} (phase : (r.state m).client i = .ready s)
    (enabled : nextAction P i (.ready s) ≠ none) :
    ∃ j ≥ m, ∃ a, r.portEmit i j = some a ∧ a.system := by
  by_contra! absent
  have stable (offset : Nat) : (r.state (m + offset)).client i = .ready s := by
    induction offset with
    | zero => exact phase
    | succ offset ih =>
      let t := m + offset
      have hb : m ≤ t := Nat.le_add_right ..
      cases event : r.portEmit i t with
      | none => exact (r.portIdle i t event).trans ih
      | some a =>
        have step := r.portStep i t event
        rw [ih] at step
        exact Action.step_keeps_ready step enabled (absent t hb a event) (fun hs =>
          nostop t ((r.portEmit_eq_some i t .stop).mp (hs ▸ event)))
  rcases fair i with occurs | disabled
  · obtain ⟨j, hj, a, hit, system⟩ := occurs m
    exact absent j hj a hit system
  · obtain ⟨j, hj, off⟩ := disabled m
    have atJ : (r.state j).client i = .ready s := by
      simpa [Nat.add_sub_of_le hj] using stable (j - m)
    exact enabled (atJ ▸ off)

private theorem Action.step_stopped {i : Fin n} {s : Phase Addr Val Local}
    {a : Action Addr Val User Decision} (h : a.step P i s .stopped) : a = .stop := by
  cases s with
  | ready state =>
    cases a with
    | user => simp [Action.step, takeUser, Option.map_eq_some_iff] at h
    | reply => simp [Action.step, takeReply] at h
    | stop => rfl
    | invoke | localStep | decide =>
      cases command : P.command i state <;> simp [Action.step, nextAction, command] at h
      all_goals rename_i c; cases c <;> simp at h
  | waiting s x k =>
    cases a with
    | reply address out => cases k <;> cases out <;> simp [Action.step, takeReply] at h
    | stop => rfl
    | user | invoke | localStep | decide => simp [Action.step, nextAction, takeUser] at h
  | stopped =>
    cases a with
    | stop => rfl
    | user | reply | invoke | localStep | decide =>
      simp [Action.step, takeUser, takeReply, nextAction] at h

theorem Run.stoppedOrigin (r : Run P value) {i : Fin n} {m : Nat}
    (phase : (r.state m).client i = .stopped) :
    ∃ j < m, r.emit j = some (.client i .stop) := by
  induction m with
  | zero => rw [r.initial.1 i] at phase; cases phase
  | succ m ih =>
    cases event : r.portEmit i m with
    | none =>
      obtain ⟨j, hj, stop⟩ := ih ((r.portIdle i m event).symm.trans phase)
      exact ⟨j, Nat.lt_succ_of_lt hj, stop⟩
    | some a =>
      have step := r.portStep i m event
      rw [phase] at step
      obtain rfl := Action.step_stopped step
      exact ⟨m, Nat.lt_succ_self _, (r.portEmit_eq_some i m _).mp event⟩

theorem Action.step_reply_ready {i : Fin n} {s t : Phase Addr Val Local}
    {x : Addr} {out : RegOutput Val} (h : (Action.reply x out).step P i s t) :
    ∃ next, t = .ready next := by
  cases s with
  | ready | stopped => simp [Action.step, takeReply] at h
  | waiting _ address k =>
    cases k <;> cases out <;> simp [Action.step, takeReply] at h
    all_goals exact ⟨_, h.2.symm⟩

/-- A surviving port with a total system program takes arbitrarily late
client commands. An outstanding invocation can delay taking the next
command, but under the strict-majority bound it cannot suppress it. -/
theorem Run.totalCorrectPortCofinal (r : Run P value)
    (registerFair : r.RegisterFair) (clientFair : r.ClientFair)
    {failed : Finset (Fin n)} {f : Nat} (bound : failed.card ≤ f) (majority : 2 * f < n)
    (stops : ∀ j i, r.emit j = some (.client i .stop) → i ∈ failed)
    {i : Fin n} (correct : i ∉ failed) (total : ∀ s, P.command i s ≠ none) :
    UnboundedlyOften (fun j => ∃ a, r.portEmit i j = some a ∧ a.system) := by
  have noStop j (h : r.emit j = some (.client i .stop)) : False := correct (stops j i h)
  have readyActs (l : Nat) (s : Local) (ready : (r.state l).client i = .ready s) :
      ∃ j ≥ l, ∃ a, r.portEmit i j = some a ∧ a.system := by
    apply r.enabledCommandActs clientFair noStop ready
    simpa [nextAction] using total s
  intro m
  cases phase : (r.state m).client i with
  | stopped =>
    obtain ⟨j, _, stop⟩ := r.stoppedOrigin phase
    exact (noStop j stop).elim
  | ready s => exact readyActs m s phase
  | waiting s x k =>
    obtain ⟨j, hj, out, hit⟩ := r.waitingResolves registerFair bound majority stops correct phase
    obtain ⟨next, ready⟩ := Action.step_reply_ready (r.portStep i j hit)
    obtain ⟨l, hl, a, occurrence, system⟩ := readyActs (j + 1) next ready
    exact ⟨l, by omega, a, occurrence, system⟩

private theorem Action.step_after_stop {i : Fin n} {t : Phase Addr Val Local}
    {a : Action Addr Val User Decision} (h : a.step P i .stopped t) :
    a = .stop ∧ t = .stopped := by
  cases a <;> simp_all [Action.step, takeUser, takeReply, nextAction]

theorem Run.stoppedAt (r : Run P value) {i : Fin n} {j m : Nat}
    (stop : r.emit j = some (.client i .stop)) (after : j < m) :
    (r.state m).client i = .stopped := by
  have base : (r.state (j + 1)).client i = .stopped :=
    r.portStep i j ((r.portEmit_eq_some i j _).mpr stop)
  have advance (t : Nat) (ht : (r.state t).client i = .stopped) :
      (r.state (t + 1)).client i = .stopped := by
    cases atT : r.portEmit i t with
    | none => exact (r.portIdle i t atT).trans ht
    | some a =>
      have step := r.portStep i t atT
      rw [ht] at step
      exact (Action.step_after_stop step).2
  induction m, after using Nat.le_induction with
  | base => exact base
  | succ t before ih => exact advance t ih

theorem Run.onlyStopAfterStop (r : Run P value) {i : Fin n} {j m : Nat}
    (stop : r.emit j = some (.client i .stop)) (after : j < m)
    {a : Action Addr Val User Decision} (atPort : r.portEmit i m = some a) : a = .stop := by
  have step := r.portStep i m atPort
  rw [r.stoppedAt stop after] at step
  exact (Action.step_after_stop step).1

section WrapperReplay

open DistributedAlgorithms.SharedMemory.AtomicSubstitution
  (ImplEvent ClientPhase BlockingStep WordReplay)

inductive Observation (User Decision : Type)
  | user (event : User)
  | localStep
  | decide (value : Decision)

abbrev Request (Addr Val : Type) := Addr × RegInput Val
abbrev Reply (Addr Val : Type) := Addr × RegOutput Val

abbrev Label (n : Nat) (Addr Val User Decision : Type) :=
  ImplEvent (Fin n) (Observation User Decision) Unit (Request Addr Val) (Reply Addr Val) Unit

def localAction : Observation User Decision → Action Addr Val User Decision
  | .user u => .user u
  | .localStep => .localStep
  | .decide d => .decide d

def visible (P : Client n Addr Val Local User Decision) (i : Fin n)
    (s : Local) (a : Observation User Decision) (t : Local) : Prop :=
  (localAction a).step P i (.ready s) (.ready t)

def invokes (P : Client n Addr Val Local User Decision) (i : Fin n)
    (s : Local) (req : Request Addr Val) : Prop :=
  ∃ k, nextAction P i (.ready s) = some (.invoke req.1 req.2, .waiting s req.1 k)

def returns (P : Client n Addr Val Local User Decision) (i : Fin n)
    (s : Local) (req : Request Addr Val) (resp : Reply Addr Val) (t : Local) : Prop :=
  ∃ k, nextAction P i (.ready s) = some (.invoke req.1 req.2, .waiting s req.1 k) ∧
    takeReply (.waiting s req.1 k) resp.1 resp.2 = some (.ready t)

def Phase.blocking : Phase Addr Val Local → ClientPhase Local (Request Addr Val)
  | .ready s => .running s
  | .waiting s x k => .blocked s (x, k.input)
  | .stopped => .stopped

def Action.label (i : Fin n) : Action Addr Val User Decision → Label n Addr Val User Decision
  | .user u => .user i (.user u)
  | .invoke x inp => .inv i (x, inp)
  | .reply x out => .resp i (x, out)
  | .localStep => .user i .localStep
  | .decide d => .user i (.decide d)
  | .stop => .stop i ()

def Event.label : Event n Addr Val User Decision → Label n Addr Val User Decision
  | .client i a => a.label i
  | .send .. | .receive .. => .house ()

def Run.labelAt (r : Run P value) (j : Nat) : Label n Addr Val User Decision :=
  match r.emit j with
  | none => .house ()
  | some (.client i .stop) =>
    match (r.state j).client i with
    | .stopped => .house ()
    | _ => .stop i ()
  | some a => a.label

def Run.word (r : Run P value) : Word (Label n Addr Val User Decision) :=
  Word.ofStream r.labelAt

private theorem Action.step_visible {i : Fin n} {s t : Phase Addr Val Local}
    {a : Observation User Decision} (h : (localAction a).step P i s t) :
    ∃ pre post, s = .ready pre ∧ t = .ready post ∧ visible P i pre a post := by
  cases s with
  | stopped | waiting => cases a <;> simp [localAction, Action.step, nextAction, takeUser] at h
  | ready pre =>
    cases a with
    | user u =>
      obtain ⟨post, _, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨pre, post, rfl, rfl, h⟩
    | localStep | decide =>
      have original := h
      cases cmd : P.command i pre <;> simp [localAction, Action.step, nextAction, cmd] at h
      all_goals rename_i command; cases command <;> simp at h
      all_goals
        first
        | subst t; exact ⟨_, _, rfl, rfl, original⟩
        | obtain ⟨_, rfl⟩ := h; exact ⟨_, _, rfl, rfl, original⟩

private theorem Action.step_invoke {i : Fin n} {s t : Phase Addr Val Local}
    {x : Addr} {inp : RegInput Val} (h : (Action.invoke x inp).step P i s t) :
    ∃ pre k, s = .ready pre ∧ t = .waiting pre x k ∧ k.input = inp ∧
      invokes P i pre (x, inp) := by
  cases s with
  | stopped | waiting => simp [Action.step, nextAction] at h
  | ready pre =>
    have original := h
    cases cmd : P.command i pre <;> simp [Action.step, nextAction, cmd] at h
    rename_i command
    cases command <;> simp at h
    all_goals
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      exact ⟨_, _, rfl, rfl, rfl, ⟨_, original⟩⟩

private theorem Run.blockingLocal (r : Run P value) (i : Fin n) (j : Nat)
    {a : Action Addr Val User Decision} (hit : r.portEmit i j = some a)
    (live : (r.state j).client i ≠ .stopped) :
    BlockingStep i (visible P i) (invokes P i) (returns P i)
      ((r.state j).client i).blocking (a.label i) ((r.state (j + 1)).client i).blocking := by
  have step := r.portStep i j hit
  cases a with
  | invoke x inp =>
    obtain ⟨pre, k, before, after, req, valid⟩ := Action.step_invoke step
    rw [before, after]
    simpa [Action.label, Phase.blocking, req] using (BlockingStep.invoke valid :
      BlockingStep i (visible P i) (invokes P i) (returns P i)
        (.running pre) (ImplEvent.inv i (x, inp)) (.blocked pre (x, inp)))
  | reply x out =>
    obtain ⟨t, after⟩ := Action.step_reply_ready step
    cases before : (r.state j).client i with
    | ready | stopped => simp [Action.step, before, takeReply] at step
    | waiting s y k =>
      have cmd := r.waitingCommand before
      have valid : returns P i s (y, k.input) (x, out) t :=
        ⟨k, cmd, by simpa [Action.step, before, after] using step⟩
      rw [after]
      exact BlockingStep.respond valid
  | stop =>
    have after : (r.state (j + 1)).client i = .stopped := step
    rw [after]
    cases before : (r.state j).client i with
    | ready => exact BlockingStep.stopRunning
    | waiting => exact BlockingStep.stopBlocked
    | stopped => exact (live before).elim
  | user u =>
    obtain ⟨pre, post, before, after, valid⟩ := Action.step_visible
      (a := .user u) step
    rw [before, after]
    exact BlockingStep.visible valid
  | localStep =>
    obtain ⟨pre, post, before, after, valid⟩ := Action.step_visible
      (a := .localStep) step
    rw [before, after]
    exact BlockingStep.visible valid
  | decide d =>
    obtain ⟨pre, post, before, after, valid⟩ := Action.step_visible
      (a := .decide d) step
    rw [before, after]
    exact BlockingStep.visible valid

/-- The concrete steps induce the blocking client executions used by
atomic-object substitution. Repeated physical stops are inert at the client. -/
def Run.blockingReplay (r : Run P value) (i : Fin n) :
    WordReplay (BlockingStep i (visible P i) (invokes P i) (returns P i))
      (.running (P.initial i)) r.word := by
  refine ⟨fun j => ((r.state j).client i).blocking, ?_, ?_, ?_⟩
  · rw [r.initial.1 i]; rfl
  · intro j a present
    have label : r.labelAt j = a := Option.some.inj present
    subst a
    cases event : r.emit j with
    | none =>
      have quiet : r.portEmit i j = none := by simp [Run.portEmit, event]
      rw [r.portIdle i j quiet]
      exact BlockingStep.remote (by simp [Run.labelAt, event, ImplEvent.portOf])
    | some e =>
      cases e with
      | send x edge msg | receive x edge msg =>
        have quiet : r.portEmit i j = none := by simp [Run.portEmit, event]
        rw [r.portIdle i j quiet]
        exact BlockingStep.remote (by simp [Run.labelAt, event, Event.label, ImplEvent.portOf])
      | client p a =>
        by_cases same : i = p
        · subst p
          have owned := (r.portEmit_eq_some i j a).mpr event
          by_cases dead : (r.state j).client i = .stopped
          · have localStep := r.portStep i j owned
            rw [dead] at localStep
            obtain ⟨rfl, after⟩ := Action.step_after_stop localStep
            rw [after, dead]
            exact BlockingStep.remote (by simp [Run.labelAt, event, dead, ImplEvent.portOf])
          · have localStep := r.blockingLocal i j owned dead
            cases a <;> try simpa [Run.labelAt, event, Event.label] using localStep
            cases phase : (r.state j).client i <;>
              simp_all [Run.labelAt, Action.label]
        · have quiet : r.portEmit i j = none := by simp [Run.portEmit, event, same]
          rw [r.portIdle i j quiet]
          apply BlockingStep.remote
          cases a <;> try simp [Run.labelAt, event, Event.label, Action.label, ImplEvent.portOf, Ne.symm same]
          cases phase : (r.state j).client p <;>
            simp [Ne.symm same]
  · intro j empty
    cases empty

theorem Run.replyOrigin (r : Run P value) {j i x out}
    (reply : r.emit j = some (.client i (.reply x out))) :
    ∃ k < j, ∃ inp, r.emit k = some (.client i (.invoke x inp)) ∧
      ∀ t, k < t → t < j → r.portEmit i t = none := by
  have step := r.portStep i j ((r.portEmit_eq_some i j _).mpr reply)
  cases phase : (r.state j).client i with
  | ready | stopped => simp [Action.step, phase, takeReply] at step
  | waiting saved address pending =>
    have same : address = x := by
      cases pending <;> cases out <;> simp [Action.step, phase, takeReply] at step <;> exact step.1
    subst address
    obtain ⟨k, before, input, beginCall, quiet⟩ := r.waitingOrigin phase
    exact ⟨k, before, input, (r.portEmit_eq_some i k _).mp beginCall, quiet⟩

theorem Run.word_inv (r : Run P value) {j i x inp} :
    r.word.get? j = some (.inv i (x, inp)) ↔ r.emit j = some (.client i (.invoke x inp)) := by
  cases event : r.emit j with
  | none => simp [Run.word, Word.ofStream, Run.labelAt, event]
  | some e =>
    cases e with
    | client p a =>
      cases a <;> try simp [Run.word, Word.ofStream, Run.labelAt, Event.label, Action.label, event]
      cases (r.state j).client p <;> simp
    | send | receive => simp [Run.word, Word.ofStream, Run.labelAt, Event.label, event]

theorem Run.word_resp (r : Run P value) {j i x out} :
    r.word.get? j = some (.resp i (x, out)) ↔ r.emit j = some (.client i (.reply x out)) := by
  cases event : r.emit j with
  | none => simp [Run.word, Word.ofStream, Run.labelAt, event]
  | some e =>
    cases e with
    | client p a =>
      cases a <;> try simp [Run.word, Word.ofStream, Run.labelAt, Event.label, Action.label, event]
      cases (r.state j).client p <;> simp
    | send | receive => simp [Run.word, Word.ofStream, Run.labelAt, Event.label, event]

theorem Run.word_stop (r : Run P value) {j i} (hit : r.word.get? j = some (.stop i ())) :
    r.emit j = some (.client i .stop) := by
  cases event : r.emit j with
  | none => simp [Run.word, Word.ofStream, Run.labelAt, event] at hit
  | some e =>
    cases e with
    | client p a =>
      cases a <;> try simp [Run.word, Word.ofStream, Run.labelAt, Event.label, Action.label, event] at hit
      cases phase : (r.state j).client p <;> simp [phase] at hit
      all_goals simp [hit]
    | send | receive => simp [Run.word, Word.ofStream, Run.labelAt, Event.label, event] at hit

theorem Run.word_stop_exists (r : Run P value) {i} :
    (∃ j, r.word.get? j = some (.stop i ())) ↔ (∃ j, r.emit j = some (.client i .stop)) := by
  constructor
  · rintro ⟨j, stop⟩
    exact ⟨j, r.word_stop stop⟩
  · intro stops
    classical
    let j := Nat.find stops
    have event : r.emit j = some (.client i .stop) := Nat.find_spec stops
    have notDead : (r.state j).client i ≠ .stopped := by
      intro dead
      obtain ⟨k, hk, h⟩ := r.stoppedOrigin dead
      exact Nat.find_min stops hk h
    refine ⟨j, ?_⟩
    cases phase : (r.state j).client i <;>
      simp_all [Run.word, Word.ofStream, Run.labelAt]

theorem Run.firstReplyOrigin (r : Run P value) {k j i x y inp out}
    (call : r.emit k = some (.client i (.invoke x inp)))
    (later : k < j) (reply : r.emit j = some (.client i (.reply y out)))
    (noEarlier : ∀ t address result, k < t → t < j →
      r.emit t ≠ some (.client i (.reply address result))) :
    x = y ∧ ∀ t, k < t → t < j → r.portEmit i t = none := by
  obtain ⟨first, before, req, beginCall, quiet⟩ := r.replyOrigin reply
  have same : first = k := by
    rcases lt_trichotomy first k with lf | eq | rf
    · have impossible := (r.portEmit_eq_some i k _).mpr call
      rw [quiet k lf later] at impossible
      contradiction
    · exact eq
    · obtain ⟨t, htk, htf, ⟨addr, result⟩, response⟩ :=
        DistributedAlgorithms.SharedMemory.AtomicSubstitution.earlier_invocation_returned
          (r.blockingReplay i) (r.word_inv.mpr call) (r.word_inv.mpr beginCall) rf
      exact (noEarlier t addr result htk (htf.trans before) (r.word_resp.mp response)).elim
  subst first
  have sameAddr := (Action.invoke.inj (Event.client.inj (Option.some.inj (call.symm.trans beginCall))).2).1
  exact ⟨sameAddr, quiet⟩

end WrapperReplay

end RegisterBank

end DistributedAlgorithms.IOA.AsyncTurnClient
