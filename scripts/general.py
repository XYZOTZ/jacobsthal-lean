import argparse
import difflib
from pathlib import Path
import re
from subprocess import run

import derive
import shift


root = derive.root
dest = root / ".local/generated/JacobsthalGeneral"
patch = root / "extensions/general.patch"
selected = shift.selected | {n for n in shift.required if "Primes.PrimeGridGeometry" in derive.closure[n]}
research = {"Research." + s for s in ["Terminal", "Occupation", "BaseRadial", "BaseOccupation",
            "LossApprox", "LossOccupation", "LossPaths", "Family", "ReferenceExpansion"]}
sources = selected | research
prefix = "JacobsthalGeneral."
sides = {"Primes.PrimeMarginalInduction", "Estimates.SourceMarginalRate", "Partitions.SourceAllInverseBins"}
# 面向两种初始状态的证明。局部停止条件仍然只在偶节点上使用。
retain = {
    "Paths.ActualTagFreezing", "Paths.MovingStopMargins", "Estimates.MovingLocalReference",
    "Paths.StoppedReferenceFinite", "Estimates.ReferenceSourceDecomposition",
    "Analysis.CompactCorrectionLimit", "Analysis.ContinuousCorrectionLimit",
    "Harmonic.CompactAnomalyTest", "Estimates.CorrectionUniformTruncation",
    "Analysis.LiteralCompactRemoval", "Estimates.ReferenceIsolatedExclusion",
}


def generalized_source(name):
    path = Path(*name.split(".")).with_suffix(".lean")
    if name in research:
        src = (root / "JacobsthalResearch" / path.name).read_text(encoding="utf-8")
        for dep in research:
            src = src.replace("import JacobsthalResearch." + dep.split(".")[1], "import " + prefix + dep)
        for dep in selected:
            for ns in (derive.description["prefix"], "JacobsthalShift."):
                src = src.replace("import " + ns + dep + "\n", "import " + prefix + dep + "\n")
        return path, src
    src = ((shift.dest if name in shift.selected else derive.upstream) / path).read_text(encoding="utf-8")
    for dep in derive.graph[name]:
        if dep in selected:
            for ns in (derive.description["prefix"], "JacobsthalShift."):
                src = src.replace("import " + ns + dep + "\n", "import " + prefix + dep + "\n")
    if name in shift.selected:
        src = src.replace("import JacobsthalResearch.FixedGate", "import JacobsthalResearch.Window")
        src = src.replace("open scoped JacobsthalResearch.Fixed", "open scoped JacobsthalResearch.ArithmeticGate\n"
                          "variable [ag : JacobsthalResearch.ArithmeticGate]")
        src = src.replace("variable [sc : JacobsthalResearch.Scale]", "variable [sc : JacobsthalResearch.Window]")
        src = src.replace("(2219/1000:ℝ)", "ag.u")
    if name not in retain:
        src = re.sub(r"(start|z)\.side\s*=\s*\.even(?=\) \(h(?:199|23|s|lo|cut|j)| → (?:199|Valid|start\.ratio))",
                     r"Valid \1.side \1.ratio", src)
        src = re.sub(r"(?<=\(hi : )([a-z]+)\.side\s*=\s*\.even\)", r"Valid \1.side \1.ratio)", src)
        src = re.sub(r"by rw \[hi\]; change 198/100 ≤ (?:z|start).ratio; linarith", "hi", src)
        src = src.replace("by rw [hi,Valid]; linarith", "hi")
    if name == "Primes.PrimeGridGeometry":
        src = src.replace("h.node.side = sideAfter .even n", "h.node.side = sideAfter start.side n")
        src = src.replace("rw [terminal_side_after,heq,hi]", "rw [terminal_side_after,heq]")
    elif name not in retain:
        src = src.replace("sideAfter .even ", "sideAfter start.side ")
    if name in sides:
        src = src.replace("Valid .odd (point m j)", "Valid start.side.flip (point m j)")
        src = src.replace("weight .odd (point m j)", "weight start.side.flip (point m j)")
    src = re.sub(r"⌊(top|z)\^2/\(Real.log \1\)\^2⌋₊", r"⌊\1^((21:ℝ)/10)⌋₊", src)
    return path, src


def regenerate():
    shift.regenerate()
    for name in sorted(sources):
        path, src = generalized_source(name)
        target = dest / path
        target.parent.mkdir(exist_ok=True, parents=True)
        target.write_text(src, encoding="utf-8", newline="\n")
    if patch.exists():
        run(["git", "apply", "--whitespace=nowarn", "--directory=" + dest.relative_to(root).as_posix(),
             patch], cwd=root, check=True)
    print(f"已生成双向筛法的 {len(sources)} 个模块，目录为 {dest}")


def save_patch():
    changes = []
    for name in sorted(sources):
        path, src = generalized_source(name)
        edited = (dest / path).read_text(encoding="utf-8")
        changes.extend(difflib.unified_diff(src.splitlines(keepends=True), edited.splitlines(keepends=True),
                                           "a/" + path.as_posix(), "b/" + path.as_posix()))
    patch.parent.mkdir(exist_ok=True, parents=True)
    patch.write_text("".join(changes), encoding="utf-8", newline="\n")
    print("双向筛法的数学修改已保存", patch, len(changes))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--save", action="store_true")
    args = parser.parse_args()
    if args.save:
        save_patch()
    else:
        regenerate()
