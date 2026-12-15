import DistributedAlgorithms.Omission

namespace DistributedAlgorithms.SynchronousFaults
open DistributedAlgorithms.Synchronous (Protocol)
open DistributedAlgorithms.Omission (Mask)

/-- Per-round fault schedule combining send-omission masks, receive/link-loss masks,
and crash-stop timing. `crashAt u = none` means process `u` never crashes;
`crashAt u = some c` means `u` crashes during round `c`, letting only recipients with
`crashSend u v = true` pass the crash filter in round `c`, emitting nothing in rounds
`t > c`, and freezing its state from round boundary `c` onward. -/
structure Schedule (n : Nat) where
  sendOpen : Mask n
  receiveOpen : Mask n
  crashAt : Fin n → Option Nat
  crashSend : Fin n → Fin n → Bool

namespace Schedule

def reliable {n : Nat} : Schedule n where
  sendOpen := Omission.allOpen
  receiveOpen := Omission.allOpen
  crashAt := fun _ => Option.none
  crashSend := fun _ _ => true

def linkLoss {n : Nat} (mask : Mask n) : Schedule n where
  sendOpen := Omission.allOpen
  receiveOpen := mask
  crashAt := fun _ => Option.none
  crashSend := fun _ _ => true

def sendOmission {n : Nat} (mask : Mask n) : Schedule n where
  sendOpen := mask
  receiveOpen := Omission.allOpen
  crashAt := fun _ => Option.none
  crashSend := fun _ _ => true

def omission {n : Nat} (sendMask receiveMask : Mask n) : Schedule n where
  sendOpen := sendMask
  receiveOpen := receiveMask
  crashAt := fun _ => Option.none
  crashSend := fun _ _ => true

def crashOnly {n : Nat} (crashAt : Fin n → Option Nat)
    (crashSend : Fin n → Fin n → Bool) : Schedule n where
  sendOpen := Omission.allOpen
  receiveOpen := Omission.allOpen
  crashAt := crashAt
  crashSend := crashSend

end Schedule

/-- Preselected (possibly coordinated) adversary actions for a fixed Byzantine process set.
A Byzantine process may emit arbitrary `M`-valued claimed sends (or silence) per round
and per recipient, and adopt an arbitrary next state at each round transition. Actual
directed edges and sender identity remain enforced by the round semantics. -/
structure Byzantine (n : Nat) (S M : Type) where
  isByzantine : Fin n → Bool
  claimedSend : Nat → Fin n → Fin n → Option M
  nextState : Nat → Fin n → S → (Fin n → Option M) → S

namespace Byzantine

def none {n : Nat} {S M : Type} : Byzantine n S M where
  isByzantine := fun _ => false
  claimedSend := fun _ _ _ => Option.none
  nextState := fun _ _ s _ => s

def preselected {n : Nat} {S M : Type}
    (isByzantine : Fin n → Bool)
    (claimedSend : Nat → Fin n → Fin n → Option M)
    (stateAt : Nat → Fin n → S) : Byzantine n S M where
  isByzantine := isByzantine
  claimedSend := claimedSend
  nextState := fun t v _ _ => stateAt t v

end Byzantine

/-- Whether an honest process `u` has not already crashed before round `t` begins. -/
def aliveAtStart {n : Nat} (sched : Schedule n) (t : Nat) (u : Fin n) : Bool :=
  match sched.crashAt u with
  | none => true
  | some c => if t ≤ c then true else false

/-- Whether an honest process `u`'s crash status allows emitting to `v` in round `t`. -/
def crashAllowsSend {n : Nat} (sched : Schedule n) (t : Nat) (u v : Fin n) : Bool :=
  match sched.crashAt u with
  | none => true
  | some c =>
    if t < c then true
    else if t = c then sched.crashSend u v
    else false

/-- Combined sender-side gate for honest processes: crash status and send-omission mask. -/
def sendGate {n : Nat} (sched : Schedule n) (t : Nat) (u v : Fin n) : Bool :=
  crashAllowsSend sched t u v && sched.sendOpen t u v

/-- Whether an honest process `v` has crashed at or before round `t`, freezing its state. -/
def isFrozen {n : Nat} (sched : Schedule n) (t : Nat) (v : Fin n) : Bool :=
  match sched.crashAt v with
  | none => false
  | some c => if c ≤ t then true else false

/-- Attempted message slot from `u` to `v` in round `t`.
Absent edges always stay silent. Byzantine processes attempt their claimed send on edges;
honest processes attempt their original protocol send while alive at round start. -/
def attempt {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (sched : Schedule n) (byz : Byzantine n S M)
    (t : Nat) (s : Fin n → S) (u v : Fin n) : Option M :=
  if p.edge u v then
    if byz.isByzantine u then
      byz.claimedSend t u v
    else if aliveAtStart sched t u then
      p.send u (s u) v
    else
      none
  else
    none

/-- Emitted message slot leaving `u` toward `v` in round `t`.
Deterministic fault precedence on the sender side: Byzantine control overrides crash
and send-omission (while remaining restricted to actual edges); honest senders are
filtered by crash status and `sendOpen`. -/
def emit {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (sched : Schedule n) (byz : Byzantine n S M)
    (t : Nat) (s : Fin n → S) (u v : Fin n) : Option M :=
  if p.edge u v then
    if byz.isByzantine u then
      byz.claimedSend t u v
    else if sendGate sched t u v then
      p.send u (s u) v
    else
      none
  else
    none

/-- Delivered message slot arriving in `v`'s inbox indexed by actual sender `u` in round `t`.
Link loss and receive omission act independently on emitted slots via `receiveOpen`. -/
def delivery {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (sched : Schedule n) (byz : Byzantine n S M)
    (t : Nat) (s : Fin n → S) (u v : Fin n) : Option M :=
  if sched.receiveOpen t u v then emit p sched byz t s u v else none

/-- Local transition of process `v` in round `t`.
Deterministic fault precedence on state updates: Byzantine processes take `byz.nextState`;
honest processes frozen by a crash at or before round `t` keep their previous state;
remaining honest processes apply `p.update` to their delivered inbox. -/
def step {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (sched : Schedule n) (byz : Byzantine n S M)
    (t : Nat) (s : Fin n → S) (v : Fin n) : S :=
  let inbox := fun u => delivery p sched byz t s u v
  if byz.isByzantine v then
    byz.nextState t v (s v) inbox
  else if isFrozen sched t v then
    s v
  else
    p.update v (s v) inbox

/-- Apply all local transitions synchronously to the same round-`t` configuration. -/
def round {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (sched : Schedule n) (byz : Byzantine n S M)
    (t : Nat) (s : Fin n → S) : Fin n → S :=
  fun v => step p sched byz t s v

/-- Fault-affected synchronous execution from `input`, indexed by round boundary `t`. -/
def run {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (input : Fin n → I) (sched : Schedule n) (byz : Byzantine n S M) :
    Nat → Fin n → S
  | 0 => fun v => p.init v (input v)
  | t + 1 => round p sched byz t (run p input sched byz t)

@[simp] theorem run_zero {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (input : Fin n → I) (sched : Schedule n) (byz : Byzantine n S M) :
    run p input sched byz 0 = fun v => p.init v (input v) := rfl

@[simp] theorem run_succ {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (input : Fin n → I) (sched : Schedule n) (byz : Byzantine n S M) (t : Nat) :
    run p input sched byz (t + 1) = round p sched byz t (run p input sched byz t) := rfl

/-- Slot counts per round: attempted, emitted onto outgoing links, and delivered. -/
def roundAttempted {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (sched : Schedule n) (byz : Byzantine n S M) (t : Nat) (s : Fin n → S) : Nat :=
  Synchronous.occupied (Omission.ports n)
    (fun uv => (attempt p sched byz t s uv.1 uv.2).isSome)

def roundEmitted {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (sched : Schedule n) (byz : Byzantine n S M) (t : Nat) (s : Fin n → S) : Nat :=
  Synchronous.occupied (Omission.ports n)
    (fun uv => (emit p sched byz t s uv.1 uv.2).isSome)

def roundDelivered {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (sched : Schedule n) (byz : Byzantine n S M) (t : Nat) (s : Fin n → S) : Nat :=
  Synchronous.occupied (Omission.ports n)
    (fun uv => (delivery p sched byz t s uv.1 uv.2).isSome)

def attempted {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (input : Fin n → I) (sched : Schedule n) (byz : Byzantine n S M) : Nat → Nat
  | 0 => 0
  | t + 1 => attempted p input sched byz t + roundAttempted p sched byz t (run p input sched byz t)

def emitted {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (input : Fin n → I) (sched : Schedule n) (byz : Byzantine n S M) : Nat → Nat
  | 0 => 0
  | t + 1 => emitted p input sched byz t + roundEmitted p sched byz t (run p input sched byz t)

def delivered {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (input : Fin n → I) (sched : Schedule n) (byz : Byzantine n S M) : Nat → Nat
  | 0 => 0
  | t + 1 => delivered p input sched byz t + roundDelivered p sched byz t (run p input sched byz t)

/-! ### Absent edges and slot containment -/

theorem emit_absent_edge {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (sched : Schedule n) (byz : Byzantine n S M)
    (t : Nat) (s : Fin n → S) (u v : Fin n) (h : p.edge u v = false) :
    emit p sched byz t s u v = none := by
  simp [emit, h]

theorem delivery_absent_edge {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (sched : Schedule n) (byz : Byzantine n S M)
    (t : Nat) (s : Fin n → S) (u v : Fin n) (h : p.edge u v = false) :
    delivery p sched byz t s u v = none := by
  simp [delivery, emit_absent_edge, h]

theorem crashAllowsSend_implies_aliveAtStart {n : Nat} (sched : Schedule n)
    (t : Nat) (u v : Fin n) (h : crashAllowsSend sched t u v = true) :
    aliveAtStart sched t u = true := by
  unfold crashAllowsSend at h
  unfold aliveAtStart
  cases hc : sched.crashAt u with
  | none => rfl
  | some c =>
    rw [hc] at h
    cases Nat.decLt t c with
    | isTrue hlt =>
      have hle : t ≤ c := Nat.le_of_lt hlt
      simp [hle]
    | isFalse hlt =>
      cases Nat.decEq t c with
      | isTrue heq =>
        subst heq
        simp
      | isFalse heq =>
        simp [hlt, heq] at h

theorem delivery_some_implies_emit_some {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (sched : Schedule n) (byz : Byzantine n S M)
    (t : Nat) (s : Fin n → S) (u v : Fin n) (m : M)
    (h : delivery p sched byz t s u v = some m) :
    emit p sched byz t s u v = some m := by
  unfold delivery at h
  cases hr : sched.receiveOpen t u v with
  | false => simp [hr] at h
  | true => simpa [hr] using h

theorem emit_some_implies_attempt_some {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (sched : Schedule n) (byz : Byzantine n S M)
    (t : Nat) (s : Fin n → S) (u v : Fin n) (m : M)
    (h : emit p sched byz t s u v = some m) :
    attempt p sched byz t s u v = some m := by
  unfold emit at h
  unfold attempt
  cases he : p.edge u v with
  | false => simp [he] at h
  | true =>
    cases hb : byz.isByzantine u with
    | false =>
      cases hg : sendGate sched t u v with
      | false => simp [he, hb, hg] at h
      | true =>
        have hc : crashAllowsSend sched t u v = true := by
          unfold sendGate at hg
          cases hca : crashAllowsSend sched t u v with
          | false => simp [hca] at hg
          | true => rfl
        have ha : aliveAtStart sched t u = true :=
          crashAllowsSend_implies_aliveAtStart sched t u v hc
        simp [he, hb, hg] at h
        simp [ha, h]
    | true =>
      simpa [he, hb] using h

theorem delivery_isSome_implies_emit_isSome {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (sched : Schedule n) (byz : Byzantine n S M)
    (t : Nat) (s : Fin n → S) (u v : Fin n)
    (h : (delivery p sched byz t s u v).isSome = true) :
    (emit p sched byz t s u v).isSome = true := by
  cases hd : delivery p sched byz t s u v with
  | none => simp [hd] at h
  | some m =>
    rw [delivery_some_implies_emit_some p sched byz t s u v m hd]
    rfl

theorem emit_isSome_implies_attempt_isSome {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (sched : Schedule n) (byz : Byzantine n S M)
    (t : Nat) (s : Fin n → S) (u v : Fin n)
    (h : (emit p sched byz t s u v).isSome = true) :
    (attempt p sched byz t s u v).isSome = true := by
  cases he : emit p sched byz t s u v with
  | none => simp [he] at h
  | some m =>
    rw [emit_some_implies_attempt_some p sched byz t s u v m he]
    rfl

private theorem occupied_mono {α : Type} (xs : List α) (f g : α → Bool)
    (h : ∀ x, f x = true → g x = true) :
    Synchronous.occupied xs f ≤ Synchronous.occupied xs g := by
  induction xs with
  | nil => simp [Synchronous.occupied]
  | cons x xs ih =>
    unfold Synchronous.occupied at ih ⊢
    cases hf : f x <;> cases hg : g x
    · simpa [List.filter, hf, hg] using ih
    · simp [List.filter, hf, hg]
      exact Nat.le_succ_of_le ih
    · have hcontra := h x hf
      rw [hg] at hcontra
      cases hcontra
    · simpa [List.filter, hf, hg] using Nat.succ_le_succ ih

theorem roundDelivered_le_roundEmitted {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (sched : Schedule n) (byz : Byzantine n S M) (t : Nat) (s : Fin n → S) :
    roundDelivered p sched byz t s ≤ roundEmitted p sched byz t s :=
  occupied_mono _ _ _ (fun uv h => delivery_isSome_implies_emit_isSome p sched byz t s uv.1 uv.2 h)

theorem roundEmitted_le_roundAttempted {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (sched : Schedule n) (byz : Byzantine n S M) (t : Nat) (s : Fin n → S) :
    roundEmitted p sched byz t s ≤ roundAttempted p sched byz t s :=
  occupied_mono _ _ _ (fun uv h => emit_isSome_implies_attempt_isSome p sched byz t s uv.1 uv.2 h)

theorem delivered_le_emitted {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (input : Fin n → I) (sched : Schedule n) (byz : Byzantine n S M) (t : Nat) :
    delivered p input sched byz t ≤ emitted p input sched byz t := by
  induction t with
  | zero => simp [delivered, emitted]
  | succ t ih =>
    exact Nat.add_le_add ih (roundDelivered_le_roundEmitted p sched byz t _)

theorem emitted_le_attempted {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (input : Fin n → I) (sched : Schedule n) (byz : Byzantine n S M) (t : Nat) :
    emitted p input sched byz t ≤ attempted p input sched byz t := by
  induction t with
  | zero => simp [emitted, attempted]
  | succ t ih =>
    exact Nat.add_le_add ih (roundEmitted_le_roundAttempted p sched byz t _)

theorem delivered_le_attempted {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (input : Fin n → I) (sched : Schedule n) (byz : Byzantine n S M) (t : Nat) :
    delivered p input sched byz t ≤ attempted p input sched byz t :=
  Nat.le_trans (delivered_le_emitted p input sched byz t)
    (emitted_le_attempted p input sched byz t)

/-! ### Fault-free schedule recovers `Synchronous.run` -/

theorem emit_reliable {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (t : Nat) (s : Fin n → S) (u v : Fin n) :
    emit p Schedule.reliable Byzantine.none t s u v = Synchronous.delivery p s u v := by
  simp [emit, Schedule.reliable, Byzantine.none, sendGate, crashAllowsSend,
    Omission.allOpen, Synchronous.delivery]

theorem delivery_reliable {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (t : Nat) (s : Fin n → S) (u v : Fin n) :
    delivery p Schedule.reliable Byzantine.none t s u v = Synchronous.delivery p s u v := by
  change emit p Schedule.reliable Byzantine.none t s u v = _
  exact emit_reliable p t s u v

theorem round_reliable {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (t : Nat) (s : Fin n → S) :
    round p Schedule.reliable Byzantine.none t s = Synchronous.round p s := by
  funext v
  change p.update v (s v) (fun u => delivery p Schedule.reliable Byzantine.none t s u v) =
    p.update v (s v) (fun u => Synchronous.delivery p s u v)
  simp only [delivery_reliable]

theorem run_reliable {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (input : Fin n → I) (t : Nat) :
    run p input Schedule.reliable Byzantine.none t = Synchronous.run p input t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp [run, ih, round_reliable]

/-! ### Link-loss and omission masks recover `Omission.run` -/

theorem emit_linkLoss {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (mask : Mask n) (t : Nat) (s : Fin n → S) (u v : Fin n) :
    emit p (Schedule.linkLoss mask) Byzantine.none t s u v = Synchronous.delivery p s u v := by
  simp [emit, Schedule.linkLoss, Byzantine.none, sendGate, crashAllowsSend,
    Omission.allOpen, Synchronous.delivery]

theorem delivery_linkLoss {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (mask : Mask n) (t : Nat) (s : Fin n → S) (u v : Fin n) :
    delivery p (Schedule.linkLoss mask) Byzantine.none t s u v =
      Omission.delivery p mask t s u v := by
  change (if mask t u v then emit p (Schedule.linkLoss mask) Byzantine.none t s u v
    else none) = Omission.delivery p mask t s u v
  simp only [emit_linkLoss, Omission.delivery]

theorem round_linkLoss {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (mask : Mask n) (t : Nat) (s : Fin n → S) :
    round p (Schedule.linkLoss mask) Byzantine.none t s = Omission.round p mask t s := by
  funext v
  change p.update v (s v) (fun u => delivery p (Schedule.linkLoss mask) Byzantine.none t s u v) =
    p.update v (s v) (fun u => Omission.delivery p mask t s u v)
  simp only [delivery_linkLoss]

theorem run_linkLoss {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (input : Fin n → I) (mask : Mask n) (t : Nat) :
    run p input (Schedule.linkLoss mask) Byzantine.none t = Omission.run p input mask t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp [run, ih, round_linkLoss, Omission.run]

theorem emit_sendOmission {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (mask : Mask n) (t : Nat) (s : Fin n → S) (u v : Fin n) :
    emit p (Schedule.sendOmission mask) Byzantine.none t s u v =
      Omission.delivery p mask t s u v := by
  cases he : p.edge u v <;> cases hm : mask t u v <;>
    simp [emit, Schedule.sendOmission, Byzantine.none, sendGate, crashAllowsSend,
      Omission.delivery, Synchronous.delivery, he, hm]

theorem delivery_sendOmission {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (mask : Mask n) (t : Nat) (s : Fin n → S) (u v : Fin n) :
    delivery p (Schedule.sendOmission mask) Byzantine.none t s u v =
      Omission.delivery p mask t s u v := by
  change emit p (Schedule.sendOmission mask) Byzantine.none t s u v = _
  exact emit_sendOmission p mask t s u v

theorem run_sendOmission {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (input : Fin n → I) (mask : Mask n) (t : Nat) :
    run p input (Schedule.sendOmission mask) Byzantine.none t = Omission.run p input mask t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change round p (Schedule.sendOmission mask) Byzantine.none t
      (run p input (Schedule.sendOmission mask) Byzantine.none t) =
      Omission.round p mask t (Omission.run p input mask t)
    rw [ih]
    funext v
    let s := Omission.run p input mask t
    change p.update v (s v)
      (fun u => delivery p (Schedule.sendOmission mask) Byzantine.none t s u v) =
      p.update v (s v) (fun u => Omission.delivery p mask t s u v)
    simp only [delivery_sendOmission]

theorem delivery_omission {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (sendMask receiveMask : Mask n) (t : Nat) (s : Fin n → S) (u v : Fin n) :
    delivery p (Schedule.omission sendMask receiveMask) Byzantine.none t s u v =
      Omission.delivery p (fun r a b => sendMask r a b && receiveMask r a b) t s u v := by
  cases he : p.edge u v <;> cases hs : sendMask t u v <;> cases hr : receiveMask t u v <;>
    simp [delivery, emit, Schedule.omission, Byzantine.none, sendGate, crashAllowsSend,
      Omission.delivery, Synchronous.delivery, he, hs, hr]

theorem round_omission {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (sendMask receiveMask : Mask n) (t : Nat) (s : Fin n → S) :
    round p (Schedule.omission sendMask receiveMask) Byzantine.none t s =
      Omission.round p (fun r a b => sendMask r a b && receiveMask r a b) t s := by
  funext v
  change p.update v (s v)
    (fun u => delivery p (Schedule.omission sendMask receiveMask) Byzantine.none t s u v) =
    p.update v (s v)
      (fun u => Omission.delivery p (fun r a b => sendMask r a b && receiveMask r a b) t s u v)
  simp only [delivery_omission]

theorem run_omission {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (input : Fin n → I) (sendMask receiveMask : Mask n) (t : Nat) :
    run p input (Schedule.omission sendMask receiveMask) Byzantine.none t =
      Omission.run p input (fun r a b => sendMask r a b && receiveMask r a b) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp [run, ih, round_omission, Omission.run]

/-! ### Crash-stop semantics -/

theorem emit_after_crash {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (sched : Schedule n) (byz : Byzantine n S M)
    (t c : Nat) (s : Fin n → S) (u v : Fin n)
    (hhonest : byz.isByzantine u = false)
    (hcrash : sched.crashAt u = some c) (hlt : c < t) :
    emit p sched byz t s u v = none := by
  have hnotlt : ¬ t < c := fun h => Nat.lt_irrefl c (Nat.lt_trans hlt h)
  have hne : ¬ t = c := fun h => by subst h; exact Nat.lt_irrefl _ hlt
  cases he : p.edge u v <;>
    simp [emit, sendGate, crashAllowsSend, he, hhonest, hcrash, hnotlt, hne]

theorem step_frozen_of_crash {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (sched : Schedule n) (byz : Byzantine n S M)
    (t c : Nat) (s : Fin n → S) (v : Fin n)
    (hhonest : byz.isByzantine v = false)
    (hcrash : sched.crashAt v = some c) (hle : c ≤ t) :
    step p sched byz t s v = s v := by
  simp [step, isFrozen, hhonest, hcrash, hle]

theorem run_frozen_after_crash {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (input : Fin n → I) (sched : Schedule n) (byz : Byzantine n S M)
    (c t : Nat) (v : Fin n)
    (hhonest : byz.isByzantine v = false)
    (hcrash : sched.crashAt v = some c) (hle : c ≤ t) :
    run p input sched byz t v = run p input sched byz c v := by
  induction hle with
  | refl => rfl
  | @step m hle' ih =>
    change step p sched byz m (run p input sched byz m) v = run p input sched byz c v
    rw [step_frozen_of_crash p sched byz m c _ v hhonest hcrash hle']
    exact ih

theorem crashOnly_noCrash_emit {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (crashAt : Fin n → Option Nat) (crashSend : Fin n → Fin n → Bool)
    (t : Nat) (s : Fin n → S) (u v : Fin n)
    (hnone : crashAt u = none) :
    emit p (Schedule.crashOnly crashAt crashSend) Byzantine.none t s u v =
      Synchronous.delivery p s u v := by
  simp [emit, Schedule.crashOnly, Byzantine.none, sendGate, crashAllowsSend,
    Omission.allOpen, hnone, Synchronous.delivery]

theorem crashOnly_preCrash_emit {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (crashAt : Fin n → Option Nat) (crashSend : Fin n → Fin n → Bool)
    (t c : Nat) (s : Fin n → S) (u v : Fin n)
    (hcrash : crashAt u = some c) (hlt : t < c) :
    emit p (Schedule.crashOnly crashAt crashSend) Byzantine.none t s u v =
      Synchronous.delivery p s u v := by
  simp [emit, Schedule.crashOnly, Byzantine.none, sendGate, crashAllowsSend,
    Omission.allOpen, hcrash, hlt, Synchronous.delivery]

theorem crashOnly_finalRound_selected_emit {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (crashAt : Fin n → Option Nat) (crashSend : Fin n → Fin n → Bool)
    (c : Nat) (s : Fin n → S) (u v : Fin n)
    (hcrash : crashAt u = some c) (hsel : crashSend u v = true) :
    emit p (Schedule.crashOnly crashAt crashSend) Byzantine.none c s u v =
      Synchronous.delivery p s u v := by
  have hnotlt : ¬ c < c := Nat.lt_irrefl c
  simp [emit, Schedule.crashOnly, Byzantine.none, sendGate, crashAllowsSend,
    Omission.allOpen, hcrash, hnotlt, hsel, Synchronous.delivery]

theorem crashOnly_finalRound_unselected_emit {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (crashAt : Fin n → Option Nat) (crashSend : Fin n → Fin n → Bool)
    (c : Nat) (s : Fin n → S) (u v : Fin n)
    (hcrash : crashAt u = some c) (hunsel : crashSend u v = false) :
    emit p (Schedule.crashOnly crashAt crashSend) Byzantine.none c s u v = none := by
  have hnotlt : ¬ c < c := Nat.lt_irrefl c
  cases he : p.edge u v <;>
    simp [emit, Schedule.crashOnly, Byzantine.none, sendGate, crashAllowsSend,
      Omission.allOpen, he, hcrash, hnotlt, hunsel]

theorem honest_emit_some {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (sched : Schedule n) (byz : Byzantine n S M)
    (t : Nat) (s : Fin n → S) (u v : Fin n) (m : M)
    (hhonest : byz.isByzantine u = false)
    (h : emit p sched byz t s u v = some m) :
    p.edge u v = true ∧ p.send u (s u) v = some m := by
  unfold emit at h
  cases he : p.edge u v with
  | false => simp [he] at h
  | true =>
    cases hg : sendGate sched t u v with
    | false => simp [he, hhonest, hg] at h
    | true =>
      simp [he, hhonest, hg] at h
      simp [h]

theorem honest_delivery_some {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (sched : Schedule n) (byz : Byzantine n S M)
    (t : Nat) (s : Fin n → S) (u v : Fin n) (m : M)
    (hhonest : byz.isByzantine u = false)
    (h : delivery p sched byz t s u v = some m) :
    p.edge u v = true ∧ p.send u (s u) v = some m :=
  honest_emit_some p sched byz t s u v m hhonest
    (delivery_some_implies_emit_some p sched byz t s u v m h)

theorem byzantine_delivery_eq {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (sched : Schedule n) (byz : Byzantine n S M)
    (t : Nat) (s : Fin n → S) (u v : Fin n)
    (hbyz : byz.isByzantine u = true) (hedge : p.edge u v = true)
    (hrecv : sched.receiveOpen t u v = true) :
    delivery p sched byz t s u v = byz.claimedSend t u v := by
  simp [delivery, emit, hbyz, hedge, hrecv]

theorem byzantine_step_eq {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (sched : Schedule n) (byz : Byzantine n S M)
    (t : Nat) (s : Fin n → S) (v : Fin n)
    (hbyz : byz.isByzantine v = true) :
    step p sched byz t s v =
      byz.nextState t v (s v) (fun u => delivery p sched byz t s u v) := by
  simp [step, hbyz]

end DistributedAlgorithms.SynchronousFaults
