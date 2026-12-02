import DistributedAlgorithms.ConsistentBroadcast
open DistributedAlgorithms.ConsistentBroadcast

def scenario (mask echoes release : Nat) : Execution 4 Nat where
  good := fun p => p.val != 0
  tag := ⟨0, 1, 7⟩
  initiated := false
  faulty := fun t p q =>
    if p.val != 0 || q.val == 0 then []
    else if t == 1 && mask.testBit (q.val-1) then [.init ⟨0, 1, 7⟩]
    else if release ≤ t && echoes.testBit (q.val-1) then [.echo ⟨0, 1, 7⟩]
    else []

def trace (a b d : Nat) : List (List Nat × Nat) :=
  let e := scenario a b d
  (List.range 7).map fun k =>
    (([1,2,3] : List (Fin 4)).map fun q => if (run e 1 (k+1)).accepted q then 1 else 0,
      physicalEchoCost e 1 (k+1))

#eval (List.range 8).flatMap fun a => (List.range 8).flatMap fun b =>
  (List.range 4).map fun d => trace a b (d+2)
