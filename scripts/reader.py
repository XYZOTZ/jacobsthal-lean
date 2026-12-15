import argparse
import base64
import gzip
import json
from pathlib import Path

from catalogue import docs, folder, load_graph, origin, root


def source_path(module):
    sub = Path(*module.split(".")).with_suffix(".lean")
    if module.startswith("JacobsthalResearch."):
        return sub
    if module.startswith("OAI."):
        return Path(".local/upstream/lean") / sub
    return Path(".local/generated") / sub


def full_name(name):
    return name if name.startswith("OAI.") else "JacobsthalResearch." + name


def data():
    graph = load_graph("General")
    with gzip.open(folder / "General-types.jsonl.gz", "rt", encoding="utf-8") as f:
        positions = {r["name"]: r for r in map(json.loads, f)}
    if graph.keys() != positions.keys():
        raise ValueError(graph.keys() ^ positions.keys())
    module_names = sorted({row["module"] for row in graph.values()})
    modules = {name: i for i, name in enumerate(module_names)}
    files = []
    line_counts = {}
    for name in module_names:
        path = source_path(name)
        text = (root / path).read_text(encoding="utf-8")
        line_counts[name] = len(text.split("\n"))
        files.append([name, path.as_posix(), origin({"module": name}), text])
    ordered = sorted(graph, key=lambda n: (graph[n]["internal"], not n.startswith("JacobsthalResearch."), n))
    indexes = {n: i for i, n in enumerate(ordered)}
    rows = []
    for name in ordered:
        row, pos = graph[name], positions[name]
        if pos["last"] > line_counts[row["module"]] + 1:
            raise ValueError((name, pos["last"], line_counts[row["module"]]))
        rows.append([name, modules[row["module"]], row["kind"], pos["first"], pos["last"],
                     pos["type"], row["axioms"], [indexes[n] for n in row["dependencies"]], row["internal"]])
    sections = json.loads((docs / "entries.json").read_text(encoding="utf-8"))
    seen = set()
    for section in sections:
        for entry in section["entries"]:
            name = full_name(entry["name"])
            if name in seen or not positions[name]["first"]:
                raise ValueError(name)
            seen.add(name)
            entry["id"] = indexes[name]
            if "statement" in entry:
                entry["statement"] = indexes[full_name(entry["statement"])]
    return {"sections": sections, "files": files, "rows": rows,
            "pin": json.loads((root / "pins/revisions.json").read_text(encoding="utf-8")),
            "toolchain": (root / "lean-toolchain").read_text().strip(),
            "license": (root / "pins/openai/LICENSE").read_text(encoding="utf-8")}


def render(out, body):
    template = (root / "scripts/reader.html").read_text(encoding="utf-8")
    payload = json.dumps(body, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
    compact = base64.b64encode(gzip.compress(payload, compresslevel=7, mtime=0)).decode("ascii")
    code = (root / "scripts/reader.js").read_text(encoding="utf-8")
    html = template.replace("@@SCRIPT@@", code).replace("@@DATA@@", compact)
    out.parent.mkdir(exist_ok=True, parents=True)
    out.write_text(html, encoding="utf-8", newline="\n")
    print(out, out.stat().st_size, "字节", len(body["rows"]), "项声明", len(body["files"]), "份源码")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="从 Lean 导出的类型、依赖、位置和已编译源码生成离线索引")
    parser.add_argument("--out", type=Path, default=docs / "定理索引.html")
    args = parser.parse_args()
    render(args.out, data())
