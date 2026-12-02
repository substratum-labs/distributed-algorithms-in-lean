import Lean
import DistributedAlgorithms

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for (name, info) in env.constants.toList do
    let publicName := privateToUserName name
    unless `DistributedAlgorithms |>.isPrefixOf publicName do continue
    let some ranges ← findDeclarationRanges? name | continue
    let body := info.value? (allowOpaque := true)
    unless body.isSome || (info matches .inductInfo _) do continue
    let some idx := env.getModuleIdxFor? name | continue
    let span := ranges.range
    let refs := (body.map Expr.getUsedConstants |>.getD #[]).map privateToUserName
    let projectRefs := refs.filter fun ref => `DistributedAlgorithms |>.isPrefixOf ref
    let row := Json.mkObj [
      ("name", toJson publicName.toString),
      ("module", toJson env.header.moduleNames[idx.toNat]!.toString),
      ("kind", toJson (if info matches .thmInfo _ then "theorem" else if info matches .inductInfo _ then "inductive" else "def")),
      ("start", toJson [span.pos.line, span.pos.column]),
      ("end", toJson [span.endPos.line, span.endPos.column]),
      ("refs", toJson (projectRefs.map Name.toString))]
    IO.println row.compress
