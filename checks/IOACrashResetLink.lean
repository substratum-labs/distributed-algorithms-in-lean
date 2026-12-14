import DistributedAlgorithms.IOA.CrashResetLink

open DistributedAlgorithms.IOA.CrashResetLink

#check @no_reliable_fifo
#print axioms no_reliable_fifo
#print axioms fair_suffix
#print axioms reset_after_emit
#print axioms splice_fair
#print axioms splice_only_reset
#print axioms Run.eventually_receive_forward
#print axioms Run.eventually_receive_back

namespace CrashResetControls

/-- A concrete local machine that retains its last received payload until
delivery, with no persistent state or application feedback. -/
def protocol : Protocol (Option Bool) (Option Bool) Bool Bool Unit where
  senderStart := none
  receiverStart r := r = none
  recoveryAvailable := ⟨none, rfl⟩
  submit _ m s := s = some m
  submitEnabled _ m := ⟨some m, rfl⟩
  emit r m s := r = some m ∧ s = none
  sendForward s p s' := s = some p ∧ s' = none
  receiveForward _ p r := r = some p
  forwardEnabled _ p := ⟨some p, rfl⟩
  sendBack _ _ _ := False
  receiveBack s _ s' := s' = s
  backEnabled s _ := ⟨s, rfl⟩
  senderLocal _ _ _ := False
  receiverLocal _ _ _ := False
  endpointTask
    | .emit _ => 1
    | _ => 0

def ready : Config (Option Bool) (Option Bool) Bool Unit := ⟨none, some true, [], []⟩
def dropped : Config (Option Bool) (Option Bool) Bool Unit := ⟨none, none, [], []⟩
def queued : Config (Option Bool) (Option Bool) Bool Unit :=
  ⟨none, none, [false, false, true], [()]⟩

example : Step protocol ready (.emit true) dropped :=
  .emit _ _ _ ⟨rfl, rfl⟩

example : Step protocol ready .resetReceiver dropped ∧
    Step protocol dropped .resetReceiver dropped :=
  ⟨.resetReceiver _ none rfl, .resetReceiver _ none rfl⟩

-- Keeping receiver memory would leave different states at the two cuts.
example : ready.receiver ≠ dropped.receiver := by decide

-- The only legal next forward reception consumes exactly one old occurrence.
example : Step protocol queued (.receiveForward false)
    { queued with receiver := some false, forward := [false, true] } :=
  .receiveForward _ _ _ _ rfl rfl

example (after : Config (Option Bool) (Option Bool) Bool Unit) :
    ¬ Step protocol queued (.receiveForward true) after := by
  intro hit
  cases hit with
  | receiveForward _ _ tail impossible _ => simp [queued] at impossible

example : Step protocol queued .resetReceiver queued :=
  .resetReceiver _ none rfl

example : ¬ Enabled protocol 3 dropped := by
  rintro ⟨a, d, taskId, step⟩
  cases step <;> simp [task, protocol, dropped] at *

example : Enabled protocol 3 ready :=
  ⟨.emit true, dropped, rfl, .emit _ _ _ ⟨rfl, rfl⟩⟩

def idleAt (c : Config (Option Bool) (Option Bool) Bool Unit) : Run protocol :=
  ⟨fun _ => c, fun _ => .idle, fun _ => .idle c⟩

example : (idleAt dropped).Fair protocol := by
  intro t k live
  obtain ⟨a, d, taskId, step⟩ := live k (Nat.le_refl k)
  change Step protocol dropped a d at step
  cases step <;> simp [task, protocol, dropped] at *

example : ¬(idleAt ready).Fair protocol := by
  intro fair
  obtain ⟨n, _, taskId⟩ := fair 3 0 (fun _ _ =>
    ⟨.emit true, dropped, rfl, .emit _ _ _ ⟨rfl, rfl⟩⟩)
  cases taskId

example : ¬(idleAt queued).Fair protocol := by
  intro fair
  obtain ⟨n, _, taskId⟩ := fair 0 0 (fun _ _ =>
    ⟨.receiveForward false, { queued with receiver := some false, forward := [false, true] },
      rfl, .receiveForward _ _ _ _ rfl rfl⟩)
  cases taskId

end CrashResetControls
