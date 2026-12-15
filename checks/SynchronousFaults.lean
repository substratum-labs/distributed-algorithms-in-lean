import DistributedAlgorithms.SynchronousFaults

open DistributedAlgorithms
open DistributedAlgorithms.SynchronousFaults

namespace SynchronousFaultControls

def sample : Synchronous.Protocol 4 Nat Nat Nat where
  edge := fun u v => (u == 0 && (v == 1 || v == 2)) || (u == 1 && v == 2)
  init := fun _ input => input
  send := fun _ state _ => some state
  update := fun _ state inbox => state + 1 + (inbox 0).getD 0 + (inbox 1).getD 0

def initial : Fin 4 → Nat := fun p => p.val + 10

def miss : Omission.Mask 4 := fun t u v => !(t == 0 && u == 0 && v == 1)
def sendFault : Schedule 4 := Schedule.sendOmission miss
def receiveFault : Schedule 4 := Schedule.linkLoss miss

-- A missing inbox slot alone cannot distinguish the two faults.
example : delivery sample sendFault Byzantine.none 0 initial 0 1 = none := by decide
example : delivery sample receiveFault Byzantine.none 0 initial 0 1 = none := by decide
example : attempt sample sendFault Byzantine.none 0 initial 0 1 = some 10 := by decide
example : emit sample sendFault Byzantine.none 0 initial 0 1 = none := by decide
example : emit sample receiveFault Byzantine.none 0 initial 0 1 = some 10 := by decide
example : run sample initial sendFault Byzantine.none 1 1 = 12 := by decide
example : run sample initial receiveFault Byzantine.none 1 1 = 12 := by decide
example : delivery sample sendFault Byzantine.none 1 initial 0 1 = some 10 := by decide

-- The same message loss changes the emitted count only for send omission.
example : (attempted sample initial sendFault Byzantine.none 1,
    emitted sample initial sendFault Byzantine.none 1,
    delivered sample initial sendFault Byzantine.none 1) = (3, 2, 2) := by decide
example : (attempted sample initial receiveFault Byzantine.none 1,
    emitted sample initial receiveFault Byzantine.none 1,
    delivered sample initial receiveFault Byzantine.none 1) = (3, 3, 2) := by decide

def crash : Schedule 4 :=
  Schedule.crashOnly (fun u => if u == 0 then some 1 else none) (fun _ v => v == 1)

def crashState (t : Nat) : Fin 4 → Nat := run sample initial crash Byzantine.none t

-- Round one retains one of the two previously open outgoing ports.
example : delivery sample crash Byzantine.none 0 (crashState 0) 0 2 = some 10 := by decide
example : delivery sample crash Byzantine.none 1 (crashState 1) 0 1 = some 11 := by decide
example : delivery sample crash Byzantine.none 1 (crashState 1) 0 2 = none := by decide
example : delivery sample crash Byzantine.none 2 (crashState 2) 0 1 = none := by decide
example : crashState 3 0 = 11 := by decide
example : crashState 2 1 = 34 := by decide

def equivocation : Byzantine 4 Nat Nat :=
  Byzantine.preselected (fun u => u == 0)
    (fun _ _ v => some (90 + v.val)) (fun _ _ => 999)

-- Byzantine choices can change their own state and payload, but do not
-- create a port or substitute a payload in the honest sender's slot.
example : delivery sample Schedule.reliable equivocation 0 initial 0 1 = some 91 := by decide
example : delivery sample Schedule.reliable equivocation 0 initial 0 2 = some 92 := by decide
example : delivery sample Schedule.reliable equivocation 0 initial 0 3 = none := by decide
example : delivery sample Schedule.reliable equivocation 0 initial 1 2 = some 11 := by decide
example : delivery sample receiveFault equivocation 0 initial 0 1 = none := by decide
example : run sample initial Schedule.reliable equivocation 1 0 = 999 := by decide
example : run sample initial Schedule.reliable equivocation 1 1 = 103 := by decide

end SynchronousFaultControls

#print axioms DistributedAlgorithms.SynchronousFaults.run_reliable
#print axioms DistributedAlgorithms.SynchronousFaults.run_linkLoss
#print axioms DistributedAlgorithms.SynchronousFaults.run_sendOmission
#print axioms DistributedAlgorithms.SynchronousFaults.run_omission
#print axioms DistributedAlgorithms.SynchronousFaults.delivered_le_emitted
#print axioms DistributedAlgorithms.SynchronousFaults.emitted_le_attempted
#print axioms DistributedAlgorithms.SynchronousFaults.emit_after_crash
#print axioms DistributedAlgorithms.SynchronousFaults.run_frozen_after_crash
#print axioms DistributedAlgorithms.SynchronousFaults.crashOnly_preCrash_emit
#print axioms DistributedAlgorithms.SynchronousFaults.crashOnly_finalRound_selected_emit
#print axioms DistributedAlgorithms.SynchronousFaults.crashOnly_finalRound_unselected_emit
#print axioms DistributedAlgorithms.SynchronousFaults.honest_delivery_some
#print axioms DistributedAlgorithms.SynchronousFaults.delivery_absent_edge
#print axioms DistributedAlgorithms.SynchronousFaults.byzantine_delivery_eq
#print axioms DistributedAlgorithms.SynchronousFaults.byzantine_step_eq
