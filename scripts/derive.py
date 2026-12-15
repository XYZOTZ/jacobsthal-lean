import argparse
import difflib
from graphlib import TopologicalSorter
import json
from pathlib import Path
from subprocess import run


root = Path(__file__).resolve().parents[1]
upstream = root / ".local/upstream/lean/OAI/NumberTheory/Jacobsthal"
description = json.loads((root / "docs/modules.json").read_text(encoding="utf-8"))
graph = description["internal"]
order = list(TopologicalSorter(graph).static_order())
closure = {}
for name in order:
    closure[name] = {name}.union(*(closure[d] for d in graph[name]))
dest = root / ".local/generated/JacobsthalScale"
patch = root / "extensions/scale.patch"
selected = {n for n in closure["Conclusions.SourceRootCompletion"]
            if "Estimates.CorrectionFloorRemainder" in closure[n]}


def base_source(name):
    path = Path(*name.split(".")).with_suffix(".lean")
    src = (upstream / path).read_text(encoding="utf-8")
    for dep in graph[name]:
        if dep in selected:
            src = src.replace("import " + description["prefix"] + dep, "import JacobsthalScale." + dep)
    if name == "Estimates.CorrectionFloorRemainder":
        src = "import JacobsthalResearch.Scale\n" + src
    if src.count("\nnamespace OAI\n") != 1:
        raise ValueError(path)
    src = src.replace("\nnamespace OAI\n", "\nnamespace OAI\nvariable [sc : JacobsthalResearch.Scale]\n")
    return path, src


def regenerate():
    for name in sorted(selected):
        path, src = base_source(name)
        target = dest / path
        target.parent.mkdir(exist_ok=True, parents=True)
        target.write_text(src, encoding="utf-8", newline="\n")
    if patch.exists():
        run(["git", "apply", "--whitespace=nowarn", "--directory=" + dest.relative_to(root).as_posix(),
             patch], cwd=root, check=True)
    print(f"已使用固定源码生成 {len(selected)} 个模块，生成目录为 {dest}")


def save_patch():
    changes = []
    for name in sorted(selected):
        path, src = base_source(name)
        edited = (dest / path).read_text(encoding="utf-8")
        changes.extend(difflib.unified_diff(src.splitlines(keepends=True), edited.splitlines(keepends=True),
                                           "a/" + path.as_posix(), "b/" + path.as_posix()))
    patch.parent.mkdir(exist_ok=True, parents=True)
    patch.write_text("".join(changes), encoding="utf-8", newline="\n")
    print("数学修改已保存", patch, len(changes))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--save", action="store_true")
    args = parser.parse_args()
    if args.save:
        save_patch()
    else:
        regenerate()
