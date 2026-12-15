import json
from pathlib import Path
from subprocess import check_output, run
import tomllib


root = Path(__file__).resolve().parents[1]
pins = root / "pins"
repo = json.loads((pins / "revisions.json").read_text())["openai"]
manifest = json.loads((pins / "openai/lake-manifest.json").read_text())
entries = {p["name"]: p for p in manifest["packages"]}
patched = ["StrongPNT", "PrimeNumberTheoremAnd", "AbsorptionCutoff"]
sparse_paths = [
    "/" + repo["path"] + "/", "/lean/lean-toolchain", "/lean/lake*",
    "/lean/README*", "/LICENSE", "/lean/ComparatorChallenges/Jacobsthal*",
    *[f"/lean/patches/{name}-lean4341.patch" for name in patched],
]


def checkout(path, url, rev, sparse=(), patch=None):
    path.mkdir(parents=True, exist_ok=True)

    def git(*args):
        run(["git", *args], cwd=path, check=True)

    if not (path / ".git").exists():
        git("init", "-q")
        git("remote", "add", "origin", url)
    if sparse:
        git("sparse-checkout", "set", "--no-cone", *sparse)
    if run(["git", "rev-parse", "--verify", "--quiet", "HEAD"], cwd=path, capture_output=True).returncode:
        opts = ["--filter=blob:none"] if sparse else []
        git("fetch", "--depth=1", *opts, "origin", rev)
        git("checkout", "--detach", "FETCH_HEAD")
    actual = check_output(["git", "rev-parse", "HEAD"], cwd=path, text=True).strip()
    if actual != rev:
        raise ValueError(f"{path}: {actual} != {rev}")
    if patch is None:
        git("diff", "--exit-code", "HEAD", "--")
    elif run(["git", "apply", "--reverse", "--check", patch], cwd=path, capture_output=True).returncode:
        git("apply", "--check", patch)
        git("apply", patch)
        git("apply", "--check", "--reverse", patch)


if __name__ == "__main__":
    upstream = root / ".local/upstream"
    checkout(upstream, repo["url"], repo["commit"], sparse_paths)
    for f in ("lean-toolchain", "lake-manifest.json", "lakefile.lean"):
        if (upstream / "lean" / f).read_text() != (pins / "openai" / f).read_text():
            raise ValueError(f)
    if (root / "lean-toolchain").read_text() != (pins / "openai/lean-toolchain").read_text():
        raise ValueError("lean-toolchain")
    deps = root / ".lake/packages"
    spec = tomllib.loads((root / "lakefile.toml").read_text())["require"]
    direct = {s["name"] for s in spec}
    for s in spec:
        e = entries[s["name"]]
        if s != dict(name=e["name"], git=e["url"], rev=e["rev"]):
            raise ValueError(s)
    # 各依赖自己的清单可能仍指向旧版本，所有版本均由 OpenAI 清单决定。
    pending = set(direct)
    done = set()
    while pending:
        name = sorted(pending)[0]
        pending.remove(name)
        e = entries[name]
        dep = deps / name.strip("«»")
        patch = upstream / f"lean/patches/{name}-lean4341.patch" if name in patched else None
        checkout(dep, e["url"], e["rev"], patch=patch)
        done.add(name)
        children = json.loads((dep / "lake-manifest.json").read_text())["packages"]
        pending.update(p["name"] for p in children if p["name"] not in done)
    selected = [{**e, "inherited": name not in direct} for name, e in entries.items() if name in done]
    lock = {**manifest, "name": "«jacobsthal-research»", "packages": selected}
    target = root / "lake-manifest.json"
    target.write_text(json.dumps(lock, ensure_ascii=False, indent=2) + "\n")
    print(f"已核对 OpenAI 提交及 {len(selected)} 个依赖的版本。")
