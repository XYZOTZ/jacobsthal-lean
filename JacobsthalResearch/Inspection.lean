import Lean

open Lean

namespace Verification

def inProject (m : Name) : Bool :=
  [`OAI.NumberTheory.Jacobsthal, `JacobsthalScale, `JacobsthalShift,
    `JacobsthalGeneral, `JacobsthalResearch].any (fun p => p.isPrefixOf m) &&
    m != `JacobsthalResearch.Inspection

def kind (c : ConstantInfo) : String :=
  match c with
  | .thmInfo _ => "theorem"
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"

/-- 逐个读取实际导入的声明，检查公理并记录类型和证明项内的工程依赖。 -/
def inventory (tag : String) : Elab.Command.CommandElabM Unit := do
  let env := (← getEnv).setExporting false
  let modules := env.header.moduleNames
  let mine := modules.map inProject
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  let mut theorems : Nat := 0
  let mut named : Nat := 0
  let mut totalModules : Nat := 0
  let root := System.FilePath.mk "logs" / "inventory"
  IO.FS.createDirAll root
  let handle ← IO.FS.Handle.mk (root / (tag ++ ".jsonl")) .write
  for i in [:modules.size] do
    unless mine[i]! do continue
    totalModules := totalModules + 1
    let m := modules[i]!
    for n in env.header.moduleData[i]!.constNames do
      let some c := env.find? n | throwError "未找到声明 {n}"
      let some idx := env.getModuleIdxFor? n | throwError "未找到模块 {n}"
      if idx.toNat != i then continue
      let ax ← collectAxioms n
      if c.isAxiom || ax.any (fun a => !allowed.contains a) then
        throwError "声明 {n} 未通过公理检查 {ax}"
      let mut deps : Array Name := #[]
      for d in c.getUsedConstantsAsSet do
        if let some j := env.getModuleIdxFor? d then
          if mine[j.toNat]! && d != n then deps := deps.push d
      let hidden := n.isInternal || isPrivateName n
      let row := Json.mkObj [
        ("module", toJson m.toString), ("name", toJson n.toString),
        ("kind", toJson (kind c)), ("internal", toJson hidden),
        ("axioms", toJson ((ax.qsort Name.lt).map Name.toString)),
        ("dependencies", toJson ((deps.qsort Name.lt).map Name.toString))]
      handle.putStrLn row.compress
      count := count + 1
      if c.isTheorem then
        theorems := theorems + 1
        unless hidden do named := named + 1
  handle.flush
  if totalModules == 0 || theorems == 0 then throwError "工程声明为空"
  logInfo m!"{tag} 公理检查通过。模块 {totalModules}，声明 {count}，定理 {theorems}，公开命名定理 {named}"

end Verification
