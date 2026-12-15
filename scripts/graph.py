from collections import Counter
from graphlib import TopologicalSorter
import json
from pathlib import Path
import subprocess

root = Path(__file__).resolve().parents[1]
repo = json.loads((root / "pins/revisions.json").read_text())["openai"]
src = root / ".local/upstream" / repo["path"]
prefix = "OAI.NumberTheory.Jacobsthal."
files = sorted(p.relative_to(src) for p in src.rglob("*.lean"))
if not files:
    raise FileNotFoundError(src)
names = [".".join(p.with_suffix("").parts) for p in files]
result = subprocess.check_output(
    ["lean", "--run", root / "scripts/Imports.lean", *files], cwd=src, text=True
)
imports = dict(zip(names, map(json.loads, result.splitlines()), strict=True))
graph = {
    n: sorted({m.removeprefix(prefix) for m in deps if m.startswith(prefix)})
    for n, deps in imports.items()
}
external = {
    n: sorted({m for m in deps if m != "Init" and not m.startswith(prefix)})
    for n, deps in imports.items()
}
order = list(TopologicalSorter(graph).static_order())
if set(order) != set(names):
    raise ValueError(set(order) - set(names))
closure = {}
depth = {}
for n in order:
    closure[n] = {n}.union(*(closure[m] for m in graph[n]))
    depth[n] = 1 + max((depth[m] for m in graph[n]), default=0)


def packages(selected):
    return sorted({dep.split(".")[0] for n in selected for dep in external[n]})


def stats(selected):
    selected = set().union(*(closure[n] for n in selected))
    return {
        "count": len(selected),
        "depth": max(depth[n] for n in selected),
        "external": packages(selected),
    }


focus = [
    "Main", "Model", "Conclusions.IteratedLogModel", "Conclusions.JacobsthalFinite",
    "Conclusions.IteratedLogBound", "Conclusions.IteratedLogBudget",
    "Conclusions.IteratedLogScales", "Conclusions.SourceRootCompletion",
    "Conclusions.JacobsthalFromRootLower", "Estimates.SourceRootErrorLower",
    "Paths.SourceStoppedCorrection", "Estimates.RootCutoffSurvivors",
    "Sieve.ResidueCountDifference", "Primes.LargePrimeDeletion",
    "Estimates.OnePairCost", "Estimates.BoundaryRadialCoefficient",
    "Estimates.SourceRootReference", "Analysis.SourceCompactErrorMass",
    "Paths.StoppedErrorReduction", "Partitions.SourceCanonicalKeyGeometry",
]
summary = {
    "commit": repo["commit"],
    "modules": len(order),
    "lines": sum(len((src / f).read_text().splitlines()) for f in files),
    "edges": sum(map(len, graph.values())),
    "groups": dict(Counter(n.partition(".")[0] for n in graph)),
    "outsideMain": sorted(set(names) - closure["Main"]),
    "nonMathlibImports": sorted({m for a in external.values() for m in a
                                 if m.split(".")[0] != "Mathlib"}),
    "minimal": stats(["Conclusions.IteratedLogModel", "Conclusions.JacobsthalFinite"]),
    "entryPoints": {n: stats([n]) for n in focus},
}
dest = root / "docs"
dest.mkdir(exist_ok=True)
for filename, data in [("modules", {"prefix": prefix, "internal": graph, "external": external}),
                       ("summary", summary)]:
    (dest / (filename + ".json")).write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n")
print(json.dumps(summary, ensure_ascii=False))
