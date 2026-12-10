import DistributedAlgorithms.IOA.AsyncGHSAtomicHandlerExecution
import DistributedAlgorithms.IOA.AsyncGHSProtocolMessages
import DistributedAlgorithms.IOA.AsyncGHSBranchGraph

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port}

omit [DecidableEq Node] [DecidableEq Port] in
/-- Interpret the atomic state as a configuration whose local outboxes
are the local fields of the atomic state (empty in the projection). -/
def atomicConfig (s : AtomicHandlerState Node Port) : Config Node Port
  | .inl i => s.localState i
  | .inr p => s.wire p

omit [DecidableEq Node] in
/-- All pending packets keep their exact order, including delivered
packets ahead of the wire and queued output after it. -/
theorem atomic_handler_view_preserves_pending (s : Config Node Port) (p : Port) :
    pendingOn G (atomicConfig (atomicHandlerView G s)) p = pendingOn G s p := by
  simp [pendingOn,atomicConfig,atomicHandlerView,atomicHandlerWire,atomicHandlerLocal,
    wirePackets,portPayloads]
  exact (List.append_assoc _ _ _).symm

omit [DecidableEq Node] in
/-- The exact probe-count predicate has the same strength in both
representations. Its endpoint tests and ordered queue counts agree. -/
theorem atomic_handler_view_preserves_probe_accounting (s : Config Node Port) :
    ProbeMessageInvariant G (atomicConfig (atomicHandlerView G s)) ↔ ProbeMessageInvariant G s := by
  simp only [ProbeMessageInvariant,probeMessages,countOn,atomic_handler_view_preserves_pending]
  rfl

omit [DecidableEq Node] in
/-- Outstanding sends affect no local branch mark. -/
theorem atomic_handler_view_preserves_branch_graph {W : WeightedLinks Node Port}
    (s : Config Node Port) :
    BranchGraph W (atomicConfig (atomicHandlerView W.toLinks s)) = BranchGraph W s := by
  rfl


end DistributedAlgorithms.GHS.Protocol

