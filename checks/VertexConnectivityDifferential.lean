import DistributedAlgorithms.VertexConnectivity
open DistributedAlgorithms ByzantineConnectivity VertexConnectivity

private def edge (n mask : Nat) (diagonal : Bool) (p q : Fin n) : Bool :=
  if p.val = q.val then diagonal else
    mask.testBit (max p.val q.val * (max p.val q.val - 1) / 2 + min p.val q.val)

private theorem edge_symmetric (n mask : Nat) (diagonal : Bool) :
    Symmetric (edge n mask diagonal) := by
  intro p q
  simp only [edge, Nat.max_comm p.val q.val, Nat.min_comm p.val q.val, eq_comm]

private def bit (b : Bool) : Nat := if b then 1 else 0

def main : IO Unit := do
  for n in [:6] do
    let graphs := if n < 5 then List.range (2 ^ (n * (n - 1) / 2)) else [0,1,31,511,1023]
    for mask in graphs do
      for diagonal in [false,true] do
        let E := edge n mask diagonal
        let symmetric := edge_symmetric n mask diagonal
        letI : DecidableRel (graph E symmetric).Adj := fun p q =>
          inferInstanceAs (Decidable (p ≠ q ∧ E p q = true))
        for deleted in [:2^n] do
          let cut : Fin n → Bool := fun p => deleted.testBit p.val
          let roundTrip := (List.finRange n).map fun p => bit (cutMask (cutFinset cut) p)
          let adjacency := (List.finRange n).flatMap fun p =>
            (List.finRange n).map fun q => bit (decide ((graph E symmetric).Adj p q))
          let reach := (List.finRange n).flatMap fun p =>
            let seed := fun q => !cut q && q == p
            (List.finRange n).map fun q =>
              bit (Synchronous.run (Synchronous.flood (cutEdges E cut)) seed n q)
          IO.println (String.intercalate "," (([n,mask,bit diagonal,deleted,cutSize cut,
            (cutFinset cut).card] ++ roundTrip ++ adjacency ++ reach).map toString))
