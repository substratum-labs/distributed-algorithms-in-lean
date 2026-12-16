import DistributedAlgorithms.BFSDiameter

open DistributedAlgorithms

private def path (u v : Fin 3) : Bool :=
  (u == 0 && v == 1) || (u == 1 && v == 0) ||
  (u == 1 && v == 2) || (u == 2 && v == 1)

example : BFSDiameter.heightAt path 1 2 2 = some 1 := by decide
example : BFSDiameter.heightAt path 0 2 2 = some 2 := by decide
example : BFSDiameter.diameterAt path 1 2 2 = some 2 := by decide

private def singleton (_ _ : Fin 1) : Bool := false

example : BFSDiameter.diameterAt singleton 0 0 0 = some 0 := by decide

example : BFSDiameter.diameterAt path 1 2 0 = none := by decide
example : BFSDiameter.scheduledDiameter path 1 = some 2 := by decide
example : BFSDiameter.scheduledHeight path 1 = some 1 := by decide
example : BFSDiameter.scheduledDiameter singleton 0 = some 0 := by decide

#print axioms BFSDiameter.foldMax_buildAggregate
#print axioms BFSDiameter.run_maxProtocol_eq_projectConfig
#print axioms BFSDiameter.messages_maxProtocol_eq
#print axioms BFSDiameter.heightAt_complete
#print axioms BFSDiameter.diameter_end_to_end
#print axioms BFSDiameter.coversReachable_rosterHorizon
#print axioms BFSDiameter.scheduledHeight_correct
#print axioms BFSDiameter.scheduledDiameter_correct
