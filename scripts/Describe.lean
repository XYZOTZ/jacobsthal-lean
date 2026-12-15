import JacobsthalResearch.Inspection
import JacobsthalResearch.MovingUniform

open Lean

/- 使用 Lean 保存的声明范围和类型，还原每个声明在源码中的位置。 -/
set_option maxHeartbeats 0 in
run_cmd do
  let env := (← getEnv).setExporting false
  let root := System.FilePath.mk "logs" / "inventory"
  IO.FS.createDirAll root
  let handle ← IO.FS.Handle.mk (root / "General-types.jsonl") .write
  let mut count : Nat := 0
  let mut positions : Nat := 0
  let mut types : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    unless Verification.inProject m do continue
    for n in env.header.moduleData[i]!.constNames do
      let some c := env.find? n | throwError "未找到声明 {n}"
      let some idx := env.getModuleIdxFor? n | throwError "未找到模块 {n}"
      if idx.toNat != i then continue
      let (first, last) ← match ← findDeclarationRanges? n with
        | none => pure (0,0)
        | some r => pure (r.range.pos.line, r.range.endPos.line)
      if 0 < first then positions := positions + 1
      let mut signature := ""
      if !(n.isInternal || isPrivateName n) then
        let t ← Elab.Command.liftTermElabM <| Meta.ppExpr c.type
        signature := t.pretty 92
        types := types + 1
      handle.putStrLn (Json.mkObj [("name", toJson n.toString),
        ("first", toJson first), ("last", toJson last), ("type", toJson signature)]).compress
      count := count + 1
  handle.flush
  logInfo m!"声明 {count}，源码位置 {positions}，公开类型 {types}"
