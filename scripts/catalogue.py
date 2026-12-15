from collections import Counter
import csv
import gzip
import json
from pathlib import Path
import sys


root = Path(__file__).resolve().parents[1]
folder = root / "logs/inventory"
docs = root / "docs"
targets = {
    "General": [
        "JacobsthalResearch.Paper.theorem199",
        "JacobsthalResearch.Paper.lemma200",
        "JacobsthalResearch.Paper.sieve_and_jacobsthal",
        "JacobsthalResearch.Paper.jacobsthal_isBigO",
        "JacobsthalResearch.Paper.all_integer_intervals",
        "JacobsthalResearch.Paper.coverage",
        "JacobsthalResearch.Sieve.h_power_01753501",
        "JacobsthalResearch.Precision.section147_table",
        "JacobsthalResearch.Precision.maximizer",
        "JacobsthalResearch.Precision.refined_power",
        "JacobsthalResearch.Paper.theorem199_peak",
        "JacobsthalResearch.Paper.strong_lemma200",
        "JacobsthalResearch.Paper.lemma200_zero",
        "JacobsthalResearch.Moving.theorem199_uniform",
        "JacobsthalResearch.Moving.lemma200_uniform",
        "JacobsthalResearch.Moving.lemma200_interval",
        "JacobsthalResearch.Moving.recover_theorem199",
        "JacobsthalResearch.Moving.recover_lemma200",
        "JacobsthalResearch.Paper.h_littleO_refined",
        "JacobsthalResearch.Paper.explicit_intervals",
        "JacobsthalResearch.Paper.arbitrary_prime_cover",
        "JacobsthalResearch.longest_prime_cover",
        "JacobsthalResearch.Interval.interval_217535",
        "JacobsthalResearch.Distance.theorem201",
        "JacobsthalResearch.Distance.theorem201_power",
        "JacobsthalResearch.Distance.increments",
        "JacobsthalResearch.Distance.integer_increments",
        "JacobsthalResearch.Interval.corollary202",
        "JacobsthalResearch.Interval.primes_in_progression",
        "JacobsthalResearch.Interval.diameter_admissible",
    ],
    "Fixed": [
        "JacobsthalResearch.improved_jacobsthal",
        "JacobsthalResearch.jacobsthal_isBigO",
        "JacobsthalResearch.all_integer_intervals",
        "JacobsthalResearch.coverage_217535",
    ],
    "Scale": ["JacobsthalResearch.Scaled.jacobsthal_06426"],
    "Original": [
        "OAI.Erdos970.Erdos970Final.erdos_970_iterated_log",
        "OAI.Erdos970.Erdos970Final.erdos_970_quadratic",
    ],
}
scopes = {"General": "双向筛法", "Fixed": "固定分界", "Scale": "原分界的中间结果", "Original": "上游原版"}
allowed = {"propext", "Classical.choice", "Quot.sound"}


def load_graph(tag):
    with gzip.open(folder / f"{tag}.jsonl.gz", "rt", encoding="utf-8") as stream:
        records = [json.loads(line) for line in stream]
    graph = {row["name"]: row for row in records}
    if len(graph) != len(records):
        raise ValueError("同一环境存在重名声明")
    for name, row in graph.items():
        if row["kind"] == "axiom" or not allowed.issuperset(row["axioms"]):
            raise ValueError((tag, name, row["axioms"]))
        missing = [n for n in row["dependencies"] if n not in graph]
        if missing:
            raise KeyError((name, missing))
    return graph


def reachable(graph, names):
    found = set()
    queue = list(names)
    while queue:
        name = queue.pop()
        if name in found:
            continue
        found.add(name)
        queue.extend(graph[name]["dependencies"])
    return found


def origin(row):
    m = row["module"]
    if m.startswith("OAI."):
        return "上游原模块"
    if m.startswith("JacobsthalResearch."):
        return "本工程模块"
    if m.startswith("JacobsthalGeneral.Research."):
        return "本工程的双向推广"
    return "上游模块的推广版本"


def public(row):
    return row["kind"] == "theorem" and not row["internal"]


def summarize(graph, selected):
    rows = [graph[n] for n in selected]
    return {
        "declarations": len(rows),
        "modulesWithDeclarations": len({r["module"] for r in rows}),
        "theorems": sum(r["kind"] == "theorem" for r in rows),
        "namedBySource": dict(sorted(Counter(origin(r) for r in rows if public(r)).items())),
        "edges": sum(len(r["dependencies"]) for r in rows),
        "axioms": sorted({ax for r in rows for ax in r["axioms"]}),
    }


def export(tag):
    graph = load_graph(tag)
    closures = {n: reachable(graph, [n]) for n in targets[tag]}
    actual = set().union(*closures.values())
    stats = {"environment": summarize(graph, graph.keys()), "targets": summarize(graph, actual),
             "byName": {n: summarize(graph, deps) for n, deps in closures.items()}}
    with gzip.open(folder / f"{tag}-theorems.tsv.gz", "wt", encoding="utf-8-sig", newline="") as f:
        writer = csv.writer(f, delimiter="\t", lineterminator="\n")
        writer.writerow(["来源", "模块", "定理", "公理依赖", *targets[tag]])
        for n in sorted(graph, key=lambda key: (graph[key]["module"], key)):
            row = graph[n]
            if public(row):
                writer.writerow([origin(row), row["module"], n, ", ".join(row["axioms"]),
                                 *("是" if n in deps else "" for deps in closures.values())])
    return stats


if __name__ == "__main__":
    tags = sys.argv[1:] or list(targets)
    for tag in tags:
        stats = export(tag)
        print(scopes[tag], stats["environment"], stats["targets"])
        out = docs / f"proof-{tag}.json"
        out.write_text(json.dumps(stats, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
