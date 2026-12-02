import DistributedAlgorithms.WeakGraph
open DistributedAlgorithms.ByzantineLower DistributedAlgorithms.ByzantineConnectivity

private def fixture (n seed : Nat) : Protocol n Nat Nat where
  init p bit := 10*p.val + if bit then 7 else 2
  send p q t old := if (p.val+2*q.val+t+seed)%4=0 then none
    else some (100*p.val+10*q.val+3*t+old)
  next p t old received :=
    (3*old+11*p.val+7*t+
      ((List.finRange n).map fun q => (q.val+1)*(received q).getD (q.val+1)).sum)%997
  decide p t old := if p.val%3+1≤t then some (old%2==0) else none

private def labelOf (roles : List Role) (p : Fin roles.length) := roles.getD p.val .A

private def edgeOf (roles : List Role) (seed : Nat) (p q : Fin roles.length) : Bool :=
  !(decide (labelOf roles p = .A ∧ labelOf roles q = .B) ||
    decide (labelOf roles p = .B ∧ labelOf roles q = .A)) &&
    (seed==0 || (p.val+q.val+seed)%4 != 0)

private def poisoned {n : Nat} (E : Adjacency n) (r : Run n Nat) : Run n Nat :=
  { r with faultyWire := fun t p q =>
      if !E p q then some (99999+100*t+10*p.val+q.val) else r.faultyWire t p q }

private def families : List (List Role) := [
    [.A,.B,.C,.D], [.A,.A,.B,.B,.C,.D], [.A,.B,.B,.C,.C,.D,.D],
    [.A,.A,.B,.B], [.A,.A,.B,.B,.D], [.A,.B,.B,.C]]

private def decisionCode : Option Bool → Nat
  | none => 0
  | some false => 1
  | some true => 2

open DistributedAlgorithms.WeakGraph in
private def weakBoundaries : IO Unit := do
  for (roles, family) in families.zipIdx do
    let ids := List.finRange roles.length
    let labels := labelOf roles
    for seed in [0, 1, 3] do
      let E := edgeOf roles seed
      let P := fixture roles.length seed
      for sheet in ([-4, -1, 0, 1, 4] : List Int) do
        for (view, tag) in ([.straight, .seam] : List DistributedAlgorithms.WeakGraph.Projection).zipIdx do
          let r := projectedRun E P labels stepInput view sheet
          let noisy := poisoned E r
          let facts := [faultCount r, (ids.all r.good).toNat,
            (ids.all (fun p => !r.input p)).toNat, (ids.all r.input).toNat]
          for t in [:4] do
            let samples := ids.flatMap fun p =>
              let copy := projectedSheet labels view sheet p
              [coverState E P labels stepInput t copy p, state (masked E P) r t p,
               state (masked E P) noisy t p, decisionCode (coverObserve E P labels stepInput t copy p),
               decisionCode (observe (masked E P) r t p), decisionCode (observe (masked E P) noisy t p)]
            let key := [toString family, toString seed, toString sheet, toString tag, toString t]
            IO.println (String.intercalate "," (key ++ (facts ++ samples).map toString))

def main (args : List String) : IO Unit := do
  if args == ["--weak"] then
    return ← weakBoundaries

  for index in [:families.length] do
    let roles := families[index]!
    let n := roles.length
    for seed in [:8] do
      let E := edgeOf roles seed
      let P := fixture n seed
      let labels := labelOf roles
      for t in [:4] do
        let refs := [false,true].flatMap fun c =>
          (List.finRange n).map (referenceState E P labels t c)
        let normal := [Projection.zero,.one,.seam].flatMap fun view =>
          (List.finRange n).map (state (masked E P) (projectionRun E P labels view) t)
        let hostile := [Projection.zero,.one,.seam].flatMap fun view =>
          (List.finRange n).map (state (masked E P) (poisoned E (projectionRun E P labels view)) t)
        IO.println (String.intercalate "," (([index,n,seed,t]++refs++normal++hostile).map toString))
