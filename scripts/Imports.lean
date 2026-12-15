import Lean.Elab.ParseImportsFast

-- Lake 使用的模块头解析器。读取源码，无需先编译这些模块。
def main (args : List String) : IO Unit := do
  for file in args do
    let header ← Lean.parseImports' (← IO.FS.readFile file) file
    IO.println (Lean.toJson (header.imports.map fun i => i.module.toString)).compress
