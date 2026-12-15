import argparse
import difflib
from pathlib import Path
import re
from subprocess import run

import derive


root = derive.root
dest = root / ".local/generated/JacobsthalShift"
patch = root / "extensions/shift.patch"
starts = {"Paths.RepresentativeStopGeometry", "Partitions.EvenThresholdGeometry",
          "Primes.PrimeProductLogCoordinates", "Paths.StopLengthBandGeometry"}
targets = {"Conclusions.SourceRootCompletion", "Estimates.RootCutoffSurvivors"}
required = set().union(*(derive.closure[n] for n in targets))
selected = {n for n in required if derive.closure[n] & starts}
if not derive.selected <= selected:
    raise ValueError(derive.selected - selected)

# 修改真实计数树的准入规则。分析部分仍然使用上游的比较多项式。
renames = {
    "childAdmitted": "refinedChild", "admitted": "refinedPath",
    "admitted_append": "refined_append", "referencePrefixes": "refinedPrefixes",
    "referencePolynomial": "polynomial", "reference_polynomial_recurrence": "refined_recurrence",
}
pattern = re.compile(r"\b(?:ReferenceAdmission\.)?(" + "|".join(renames) + r")\b")


def base_source(name):
    path = Path(*name.split(".")).with_suffix(".lean")
    src = ((derive.dest if name in derive.selected else derive.upstream) / path).read_text(encoding="utf-8")
    for dep in derive.graph[name]:
        if dep in selected:
            for prefix in (derive.description["prefix"], "JacobsthalScale."):
                src = src.replace("import " + prefix + dep, "import JacobsthalShift." + dep)
    if name in starts:
        src = "import JacobsthalResearch.FixedGate\n" + src
    if name not in {"Estimates.ReferenceSourceDecomposition", "Estimates.SourceRootReference"}:
        src = pattern.sub(lambda m: renames[m[1]], src)
    src = src.replace("\nnamespace OAI\n",
                      "\nnamespace OAI\nopen scoped JacobsthalResearch.Fixed\n"
                      "open JacobsthalResearch (" + " ".join(renames.values()) + ")\n")
    return path, src


def regenerate():
    derive.regenerate()
    for name in sorted(selected):
        path, src = base_source(name)
        target = dest / path
        target.parent.mkdir(exist_ok=True, parents=True)
        target.write_text(src, encoding="utf-8", newline="\n")
    if patch.exists():
        run(["git", "apply", "--whitespace=nowarn", "--directory=" + dest.relative_to(root).as_posix(),
             patch], cwd=root, check=True)
    print(f"已使用固定源码生成 {len(selected)} 个新分界模块，生成目录为 {dest}")


def save_patch():
    changes = []
    for name in sorted(selected):
        path, src = base_source(name)
        edited = (dest / path).read_text(encoding="utf-8")
        changes.extend(difflib.unified_diff(src.splitlines(keepends=True), edited.splitlines(keepends=True),
                                           "a/" + path.as_posix(), "b/" + path.as_posix()))
    patch.parent.mkdir(exist_ok=True, parents=True)
    patch.write_text("".join(changes), encoding="utf-8", newline="\n")
    print("新分界的数学修改已保存", patch, len(changes))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--save", action="store_true")
    args = parser.parse_args()
    if args.save:
        save_patch()
    else:
        regenerate()
