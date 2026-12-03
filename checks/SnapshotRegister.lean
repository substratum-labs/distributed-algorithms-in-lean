import DistributedAlgorithms.SharedMemory.SnapshotRegister

open DistributedAlgorithms.SharedMemory.SnapshotRegister

#print axioms BoundedLabels.snapshotStep_preserves_reachableInv
#print axioms BoundedLabels.publishStep_preserves_reachableInv
#print axioms TimestampValue.Run.lift_initialized
#print axioms TimestampValue.Step.encode
#print axioms TimestampValue.Run.bounded_finite_linearizable
#print axioms TimestampValue.InfiniteRun.bounded_infinite_linearizable
#print axioms TimestampValue.Run.bounded_pending_enabled
#print axioms TimestampValue.InfiniteRun.wait_free
#print axioms TimestampValue.Run.completed_accesses
#print axioms TimestampValue.finite_configuration
#print axioms TimestampValue.Step.relabel_serial
#print axioms TimestampValue.Step.backend
#print axioms TimestampValue.Step.backend_update
#print axioms TimestampValue.Run.backend_replay
#print axioms TimestampValue.bounded_snapshot_supplies_primitives
#print axioms TimestampValue.scannerFor_injective
#print axioms TimestampValue.backend_scan_cost
#print axioms TimestampValue.backend_write_cost
#print axioms TimestampValue.Client.Move.reconstitute
#print axioms TimestampValue.componentStep.realize
#print axioms TimestampValue.contracted_finite_linearizable
#print axioms TimestampValue.bounded_backend_finite_linearizable
